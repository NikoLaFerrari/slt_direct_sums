/-
Selection along the finite restrictions of an arbitrary record universe.
An event is a predicate on lists of records. A selected family realizes
every finite group of its events above every prescribed restriction.
-/
import .Maximal
import .Count
noncomputable theory
namespace ds
namespace extend
local attribute [instance] classical.prop_decidable
variables {A B : Type}

def part (u v : list A) := ∀ a ∈ u, a ∈ v
def possible (D : (list A → Prop) → Prop) :=
  ∀ (u : list A) (L : list (list A → Prop)), (∀ p ∈ L,D p) →
     ∃ v,part u v ∧ ∀ p : list A → Prop,p ∈ L → p v

lemma higher {L : (A → Prop) → Prop} (c : chain L) (s : list A)
  (h : ∀ a ∈ s,sup L a) (p : A → Prop) (hp : L p) :
  ∃ q,L q ∧ inc p q ∧ ∀ a ∈ s,q a :=
begin
  induction s with a s ih generalizing p,
  { exact ⟨p,hp,inc.refl _,λ b e,false.elim e⟩ },
  { cases h a (or.inl rfl) with r hr,
    cases ih (λ b e,h b (or.inr e)) p hp with q hq,
    cases c r q hr.1 hq.1 with l g,
    { refine ⟨q,hq.1,hq.2.1,_⟩, intros b e, cases e with e e,
      { subst b, exact l a hr.2 }, { exact hq.2.2 b e } },
    { refine ⟨r,hr.1,hq.2.1.trans g,_⟩, intros b e, cases e with e e,
      { subst b, exact hr.2 }, { exact g b (hq.2.2 b e) } } }
end

lemma full_family (A : Type) :
  ∃ D : (list A → Prop) → Prop,possible D ∧ (∀ p,¬ D p → D (λ x,¬p x)) :=
begin
  have hc : ∀ L,chain L → inc L (@possible A) → possible (sup L),
  { intros L c i u s hs, cases s with p s,
    { exact ⟨u,λ a h,h,λ a h,false.elim h⟩ },
    { cases hs p (or.inl rfl) with q hq,
      cases higher c _ hs q hq.1 with r hr,
      exact i r hr.1 u _ hr.2.2 } },
  cases maximal possible hc with D hd,
  refine ⟨D,hd.1,_⟩, intros p hn,
  let insert := λ (a : list A → Prop) b, D b ∨ b = a,
  have maximality : ∀ a,possible (insert a) → D a :=
    λ a ha,hd.2 _ ha (λ b e,or.inl e) a (or.inr rfl),
  have den : ∃ (u : list A) (s : list (list A → Prop)),
      (∀ a ∈ s,D a) ∧ ∀ v,part u v → (∀ a : list A → Prop,a ∈ s → a v) → ¬p v,
  { by_contra nf, apply hn, apply maximality, intros u l hl,
    let s := keep D l,
    have sub : ∀ a ∈ s,D a := λ a e, (kept.1 e).2,
    by_contra bad, apply nf, refine ⟨u,s,sub,_⟩,
    intros v huv h hp, apply bad, refine ⟨v,huv,_⟩,
    intros a ha, cases hl a ha with k e,
    { exact h a (kept.2 ⟨ha,k⟩) },
    { subst a, exact hp } },
  cases den with u hu, cases hu with s hs,
  apply maximality, intros v l hl,
  have sub : ∀ a ∈ s ++ keep D l,D a,
  { intros a e, rw list.mem_append at e, cases e with ha ha,
    { exact hs.1 _ ha }, { exact (kept.1 ha).2 } },
  cases hd.1 (u ++ v) _ sub with w hw,
  refine ⟨w,λ a e, hw.1 _ (list.mem_append.2 (or.inr e)),_⟩,
  intros a ha, cases hl a ha with k e,
  { exact hw.2 a (list.mem_append.2 (or.inr (kept.2 ⟨ha,k⟩))) },
  { subst a, exact hs.2 w (λ x e,hw.1 x (list.mem_append.2 (or.inl e)))
      (λ a e,hw.2 a (list.mem_append.2 (or.inl e))) }
end

end extend
end ds

namespace ds
namespace extend
local attribute [instance] classical.prop_decidable
variables {A B : Type} {D : (list A → Prop) → Prop}

lemma realize (h : possible D) (u : list A) (s : list B) (p : B → list A → Prop)
  (yes : ∀ b ∈ s,D (p b)) :
  ∃ v,part u v ∧ ∀ b ∈ s,p b v :=
begin
  have hh : ∀ q ∈ s.map p, D q,
  { intros q e, cases from_map e with b hb, rw ←hb.2, exact yes _ hb.1 },
  cases h u _ hh with v hv,
  exact ⟨v,hv.1,λ b hb,hv.2 _ (memmap p hb)⟩
end

lemma select (h : possible D) (complete : ∀ p, ¬D p → D (λ x,¬p x))
  (u : list A) (s : list B) (p : B → list A → Prop)
  (works : ∀ v,part u v → ∃ b,b ∈ s ∧ p b v) :
  ∃ b,b ∈ s ∧ D (p b) :=
begin
  by_contra bad,
  have no : ∀ b ∈ s,D (λ v,¬p b v) :=
    λ b hb,complete _ (λ hh,bad ⟨b,hb,hh⟩),
  cases realize h u s (λ b v,¬p b v) no with v hv,
  cases works v hv.1 with b hb, exact hv.2 b hb.1 hb.2
end

lemma part.trans {u v w : list A} (h : part u v) (g : part v w) : part u w :=
  λ a e, g _ (h _ e)

lemma part.map (f : A → B) {u v : list A} (h : part u v) :
  part (u.map f) (v.map f) :=
begin
  intros b hb, cases from_map hb with a ha,
  rw ←ha.2, exact memmap f (h a ha.1)
end

end extend
end ds
