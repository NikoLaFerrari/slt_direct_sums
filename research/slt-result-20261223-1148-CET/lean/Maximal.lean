/-
A maximality principle for families of predicates closed under unions of
chains. The empty chain is allowed. Only Lean's core library is used.
-/
noncomputable theory
namespace ds
namespace extend
local attribute [instance] classical.prop_decidable
variables {A : Type}

def inc (p q : A → Prop) : Prop := ∀ a, p a → q a

lemma inc.refl (p : A → Prop) : inc p p := λ _ h, h
lemma inc.trans {p q r : A → Prop} (h : inc p q) (g : inc q r) :
  inc p r := λ a e, g a (h a e)
lemma inc.eq {p q : A → Prop} (h : inc p q) (g : inc q p) :
  p = q := funext (λ a,propext ⟨h a,g a⟩)

def chain (D : (A → Prop) → Prop) := ∀ p q, D p → D q → inc p q ∨ inc q p
def sup (D : (A → Prop) → Prop) : A → Prop := λ a,∃ p,D p ∧ p a
lemma into {D : (A → Prop) → Prop} {p} (h : D p) : inc p (sup D) :=
  λ a ha, ⟨p,h,ha⟩
lemma below {D : (A → Prop) → Prop} {p} (h : ∀ q,D q → inc q p) :
  inc (sup D) p :=
begin
  intros a ha, cases ha with q hq, exact h q hq.1 a hq.2
end

variables (f : (A → Prop) → (A → Prop))
def closed (D : (A → Prop) → Prop) :=
  (∀ p,D p → D (f p)) ∧ (∀ L,chain L → inc L D → D (sup L))
def stages (p : A → Prop) : Prop := ∀ D,closed f D → D p

lemma closed_stages : closed f (stages f) :=
begin
  split,
  { intros p hp D h, exact h.1 p (hp D h) },
  { intros L c m D h, exact h.2 L c (λ p hp,m p hp D h) }
end

def cuts (p : A → Prop) := ∀ q,stages f q → inc q p ∨ inc (f p) q
def ready (p : A → Prop) := ∀ q,stages f q → inc q p → q ≠ p → inc (f q) p

lemma cut_of_ready (ex : ∀ p,inc p (f p)) {p} (h : ready f p) : cuts f p :=
begin
  let D := λ q, stages f q ∧ (inc q p ∨ inc (f p) q),
  have hd : closed f D,
  { split,
    { intros q hq,
      refine ⟨(closed_stages f).1 q hq.1,_⟩,
      cases hq.2 with l r,
      { by_cases eq : q = p,
        { subst q, exact or.inr (inc.refl _) },
        { exact or.inl (h q hq.1 l eq) } },
      { exact or.inr (r.trans (ex q)) } },
    { intros L c m,
      refine ⟨(closed_stages f).2 L c (λ q hq,(m q hq).1),_⟩,
      by_cases hl : ∀ q,L q → inc q p,
      { exact or.inl (below hl) },
      { right, by_contra hn, apply hl,
        intros q hq, cases (m q hq).2 with l r,
        { exact l }, { exact false.elim (hn (r.trans (into hq))) } } } },
  intros q hq, exact (hq D hd).2
end
end extend
end ds

namespace ds
namespace extend
local attribute [instance] classical.prop_decidable
variables {A : Type}

lemma fixed (f : (A → Prop) → (A → Prop)) (ex : ∀ p,inc p (f p)) :
  ∃ p, stages f p ∧ f p = p :=
begin
  have hr : closed f (ready f),
  { split,
    { intros p hp q hq hle hn,
      cases cut_of_ready f ex hp q hq with l r,
      { by_cases eq : q = p,
        { subst q, exact inc.refl _ },
        { exact (hp q hq l eq).trans (ex p) } },
      { exact false.elim (hn (hle.eq r)) } },
    { intros L c m q hq hle hn,
      by_contra nf, apply hn, apply hle.eq, apply below,
      intros p hp, by_contra np,
      cases cut_of_ready f ex (m p hp) q hq with l r,
      { have ne : q ≠ p := λ e, np (by rw e; exact inc.refl _),
        exact nf ((m p hp q hq l ne).trans (into hp)) },
      { exact np ((ex p).trans r) } } },
  have c : chain (stages f),
  { intros p q hp hq,
    cases cut_of_ready f ex (hp _ hr) q hq with l r,
    { exact or.inr l }, { exact or.inl ((ex p).trans r) } },
  have h := (closed_stages f).2 _ c (inc.refl _),
  exact ⟨_,h,(into ((closed_stages f).1 _ h)).eq (ex _)⟩
end

theorem maximal (D : (A → Prop) → Prop)
  (h : ∀ L,chain L → inc L D → D (sup L)) :
  ∃ p,D p ∧ ∀ q,D q → inc p q → inc q p :=
begin
  by_contra bad,
  have moves : ∀ p,∃ q,inc p q ∧ (D p → D q ∧ ¬inc q p),
  { intro p, by_cases hp : D p,
    { by_contra impossible, apply bad, refine ⟨p,hp,_⟩,
      intros q hq l, by_contra n,
      apply impossible, exact ⟨q,l,λ _,⟨hq,n⟩⟩ },
    { exact ⟨p,inc.refl _,λ e,false.elim (hp e)⟩ } },
  cases classical.axiom_of_choice moves with f hf,
  cases fixed f (λ p,(hf p).1) with p hp,
  have cl : closed f D := ⟨λ q hq,((hf q).2 hq).1,h⟩,
  apply ((hf p).2 (hp.1 D cl)).2, rw hp.2, exact inc.refl _
end

end extend
end ds
