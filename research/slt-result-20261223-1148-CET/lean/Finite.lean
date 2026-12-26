/-
Small, self-contained finite cardinality library for the dimension statements.
-/
import .Systems
noncomputable theory
namespace ds
open function
local attribute [instance] classical.prop_decidable
variables {A B : Type}

def simple : list A → Prop
| [] := true
| (a :: l) := a ∉ l ∧ simple l

def size (A : Type) (n : ℕ) := ∃ l : list A, simple l ∧ (∀ x, x ∈ l) ∧ l.length = n

lemma from_map {f : A → B} {l : list A} {b : B} (h : b ∈ l.map f) :
  ∃ x, x ∈ l ∧ f x = b :=
begin
  induction l with a l ih,
  { cases h },
  { cases h with he he,
    { exact ⟨a,or.inl rfl,he.symm⟩ },
    { cases ih he with x hx, exact ⟨x,or.inr hx.1,hx.2⟩ } }
end

lemma simple.map_on {l : list A} (h : simple l) {f : A → B}
  (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : simple (l.map f) :=
begin
  induction l with a l ih,
  { exact trivial },
  { rw [list.map_cons,simple], rw simple at h,
    refine ⟨_,ih h.2 (λ x hx y hy, hf x (or.inr hx) y (or.inr hy))⟩,
    intro he, cases from_map he with x hx,
    exact h.1 ((hf x (or.inr hx.1) a (or.inl rfl) hx.2) ▸ hx.1) }
end

lemma simple.map {l : list A} (h : simple l) {f : A → B} (hf : injective f) :
  simple (l.map f) := h.map_on (λ a ha b hb, @hf a b)

lemma simple.append {l t : list A} (h : simple l) (ht : simple t)
  (d : ∀ a ∈ l, a ∉ t) : simple (l ++ t) :=
begin
  induction l with a l ih,
  { exact ht },
  { rw simple at h, rw [list.cons_append,simple],
    refine ⟨_,ih h.2 (λ x hx, d x (or.inr hx))⟩,
    intro ha, rw list.mem_append at ha, cases ha with ha ha,
    { exact h.1 ha }, { exact d _ (or.inl rfl) ha } }
end

lemma simple.le {l t : list A} (h : simple l) (cover : ∀ x ∈ l, x ∈ t) :
  l.length ≤ t.length :=
begin
  induction l with a l ih generalizing t,
  { exact nat.zero_le _ },
  { rw simple at h,
    cases smaller_list (cover a (or.inl rfl)) with s hs,
    rw ←hs.1, apply nat.succ_le_succ, apply ih h.2,
    intros x hx, apply hs.2.1 _ (cover _ (or.inr hx)), intro e, subst x, exact h.1 hx }
end

lemma simple.inject {l : list A} {t : list B} (h : simple l)
  (f : A → B) (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b)
  (cover : ∀ a ∈ l, f a ∈ t) : l.length ≤ t.length :=
begin
  rw ←list.length_map f l, apply (h.map_on hf).le,
  intros b hb, cases from_map hb with x hx, rw ←hx.2, exact cover _ hx.1
end

lemma size_empty : size empty 0 := ⟨[],trivial,λ x, empty.rec _ x,rfl⟩
lemma size_unit : size unit 1 :=
  ⟨[()],⟨by intro h; cases h,trivial⟩,by intro x; cases x; exact or.inl rfl,rfl⟩
lemma size_bool : size bool 2 :=
  ⟨[ff,tt],by simp [simple],by intro x; cases x; simp,rfl⟩

namespace size
variables {m n : ℕ}

lemma finite (h : size A m) : listed A :=
by cases h with l h; exact ⟨l,h.2.1⟩

lemma le (h : size A m) (k : size B n) (f : A → B) (hf : injective f) : m ≤ n :=
begin
  cases h with l h, cases k with t k, rw [←h.2.2,←k.2.2],
  exact h.1.inject f (λ x hx y hy, @hf x y) (λ x hx, k.2.1 _)
end

lemma opt (h : size A m) : size (option A) (m+1) :=
begin
  cases h with l h, refine ⟨none :: l.map some,_,_,_⟩,
  { rw simple, refine ⟨_,h.1.map (λ x y eq, option.some.inj eq)⟩,
    intro he, cases from_map he with x hx, cases hx.2 },
  { intro x, cases x with x, { exact or.inl rfl }, { exact or.inr (memmap _ (h.2.1 x)) } },
  { simp [h.2.2] }
end

lemma sum (h : size A m) (k : size B n) : size (A ⊕ B) (m+n) :=
begin
  cases h with l h, cases k with t k,
  refine ⟨l.map sum.inl ++ t.map sum.inr,_,_,_⟩,
  { apply (h.1.map (λ x y eq, sum.inl.inj eq)).append (k.1.map (λ x y eq,sum.inr.inj eq)),
    intros a ha hb, cases from_map ha with x hx, cases from_map hb with y hy,
    cases hx.2.trans hy.2.symm },
  { intro x, rw list.mem_append, cases x with a b,
    { exact or.inl (memmap _ (h.2.1 a)) }, { exact or.inr (memmap _ (k.2.1 b)) } },
  { simp [h.2.2,k.2.2] }
end

end size
end ds
namespace ds
variables {A B : Type} {m n : ℕ}

lemma from_bind {f : A → list B} {l : list A} {b : B} (h : b ∈ l.bind f) :
  ∃ x, x ∈ l ∧ b ∈ f x :=
begin
  induction l with a l ih,
  { cases h },
  { rw [list.cons_bind,list.mem_append] at h, cases h with he he,
    { exact ⟨a,or.inl rfl,he⟩ },
    { cases ih he with x hx, exact ⟨x,or.inr hx.1,hx.2⟩ } }
end

lemma size.prod (h : size A m) (k : size B n) : size (A × B) (m*n) :=
begin
  cases h with l h, cases k with t k,
  let f := λ a : A, t.map (prod.mk a),
  have aux : ∀ s : list A, simple s →
    simple (s.bind f) ∧ (s.bind f).length = s.length * t.length,
  { intro s, induction s with a s ih,
    { exact λ _,⟨trivial,(nat.zero_mul _).symm⟩ },
    { intro h, rw simple at h, rw list.cons_bind, cases ih h.2 with hg hl,
      split,
      { have hs : simple (t.map (prod.mk a)) := k.1.map
          (show function.injective (prod.mk a : B → A × B), from λ x y eq,congr_arg prod.snd eq),
        apply hs.append hg,
        { intros p hp hq, cases from_map hp with x hx, cases from_bind hq with b hb,
          cases from_map hb.2 with y hy,
          have e : a = b := congr_arg prod.fst (hx.2.trans hy.2.symm),
          subst b, exact h.1 hb.1 } },
      { rw [list.length_append,hl], change (t.map (prod.mk a)).length + _ = s.length.succ * _, 
        rw [list.length_map,nat.succ_mul,nat.add_comm] } } },
  refine ⟨l.bind f,(aux l h.1).1,_,by rw [(aux l h.1).2,h.2.2,k.2.2]⟩,
  intro p, cases p with a b, exact membind f (h.2.1 a) (memmap (prod.mk a) (k.2.1 b))
end

lemma listed.size (h : listed A) : ∃ n, size A n :=
begin
  cases h with l hl,
  have sub : ∀ t : list A, ∃ s : list A, simple s ∧ ∀ x ∈ t, x ∈ s,
  { intro t, induction t with a t ih,
    { exact ⟨[],trivial,λ x hx,hx⟩ },
    { cases ih with s hs, by_cases ha : a ∈ s,
      { refine ⟨s,hs.1,_⟩, intros x hx, cases hx with he ht,
        { subst x, exact ha }, { exact hs.2 x ht } },
      { refine ⟨a :: s,⟨ha,hs.1⟩,_⟩,
        intros x hx, cases hx with he ht,
        { exact or.inl he }, { exact or.inr (hs.2 x ht) } } } },
  cases sub l with s hs, exact ⟨s.length,s,hs.1,λ x,hs.2 x (hl x),rfl⟩
end

lemma any_size (n : ℕ) : ∃ A : Type, size A n :=
begin
  induction n with n ih,
  { exact ⟨empty,size_empty⟩ },
  { cases ih with A h, exact ⟨option A,h.opt⟩ }
end

end ds
