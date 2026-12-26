/-
Filtering and counting finite lists. All sums below count occurrences.
-/
import .Dimension
noncomputable theory
namespace ds
local attribute [instance] classical.prop_decidable
variables {A B : Type} {a : A} {l t : list A}

noncomputable def keep (p : A → Prop) : list A → list A
| [] := []
| (a :: l) := if p a then a :: keep l else keep l

lemma kept {p : A → Prop} : a ∈ keep p l ↔ a ∈ l ∧ p a :=
begin
  induction l with x l ih,
  { exact ⟨λ h,false.elim h,λ h,false.elim h.1⟩ },
  { rw keep, by_cases hx : p x,
    { rw [if_pos hx,list.mem_cons_iff,ih,list.mem_cons_iff],
      split,
      { intro h, cases h with h h, { subst a, exact ⟨or.inl rfl,hx⟩ },
        { exact ⟨or.inr h.1,h.2⟩ } },
      { intro h, cases h.1 with h' h', { exact or.inl h' }, { exact or.inr ⟨h',h.2⟩ } } },
    { rw [if_neg hx,ih,list.mem_cons_iff],
      refine ⟨λ h,⟨or.inr h.1,h.2⟩,_⟩,
      intro h, cases h.1 with he he,
      { subst a, exact false.elim (hx h.2) }, { exact ⟨he,h.2⟩ } } }
end

lemma simple.keep (h : simple l) (p : A → Prop) : simple (ds.keep p l) :=
begin
  induction l with a l ih,
  { exact trivial },
  { rw simple at h, rw ds.keep, by_cases ha : p a,
    { rw [if_pos ha,simple], exact ⟨λ he,h.1 (kept.1 he).1,ih h.2⟩ },
    { rw if_neg ha, exact ih h.2 } }
end

def number (l : list A) (p : A → Prop) := (keep p l).length

lemma total_split (l : list A) (p : A → Prop) :
  number l p + number l (λ x,¬p x) = l.length :=
begin
  unfold number, induction l with a l ih,
  { refl },
  { by_cases ha : p a,
    { have t : ¬¬p a := λ h,h ha,
      rw [keep,keep,if_pos ha,if_neg t],
      rw [list.length_cons,list.length_cons,nat.succ_add,ih] },
    { rw [keep,keep,if_neg ha,if_pos ha],
      rw [list.length_cons,list.length_cons,nat.add_succ,ih] } }
end

lemma number_mono {p q : A → Prop} (h : ∀ x ∈ l, p x → q x) :
  number l p ≤ number l q :=
begin
  unfold number, induction l with a l ih,
  { exact nat.le_refl _ },
  { have m := ih (λ x hx, h x (or.inr hx)),
    rw [keep,keep], by_cases ha : p a,
    { rw [if_pos ha,if_pos (h _ (or.inl rfl) ha)], exact nat.succ_le_succ m },
    { rw if_neg ha, by_cases hq : q a,
      { rw if_pos hq, exact nat.le_trans m (nat.le_succ _) },
      { rw if_neg hq, exact m } } }
end

lemma simple.subtype (h : simple l) {p : A → Prop} (hi : ∀ x, x ∈ l ↔ p x) :
  size {x : A // p x} l.length :=
begin
  have lift : ∀ t : list A, simple t → (∀ x ∈ t, p x) →
      ∃ s : list {x : A // p x}, simple s ∧ s.map subtype.val = t,
  { intro t, induction t with a t ih,
    { exact λ _ _,⟨[],trivial,rfl⟩ },
    { intros hq hy, rw simple at hq, cases ih hq.2 (λ x hx,hy x (or.inr hx)) with s hs,
      let e : {x : A // p x} := ⟨a,hy a (or.inl rfl)⟩,
      refine ⟨e :: s,⟨_,hs.1⟩,_⟩,
      { intro he, apply hq.1, rw ←hs.2, exact memmap subtype.val he },
      { rw [list.map_cons,hs.2] } } },
  cases lift l h (λ x, (hi x).1) with s hs, refine ⟨s,hs.1,_,_⟩,
  { intro x, have he := (hi x.val).2 x.property, rw ←hs.2 at he,
    cases from_map he with a ha, have e : a = x := subtype.eq ha.2,
    exact e ▸ ha.1 },
  { rw [←hs.2,list.length_map] }
end

lemma simple.elements (h : simple l) : size {x : A // x ∈ l} l.length :=
  h.subtype (λ x,iff.rfl)

lemma simple.count (h : simple l) (cover : ∀ x, x ∈ l) (p : A → Prop) :
  size {x : A // p x} (number l p) :=
  (h.keep p).subtype (λ x,⟨λ hx,(kept.1 hx).2,λ hx,kept.2 ⟨cover x,hx⟩⟩)

end ds
namespace ds
variables {A B : Type} {a : A} {l : list A} {f g : A → ℕ}
local attribute [instance] classical.prop_decidable

def total : list A → (A → ℕ) → ℕ
| [] f := 0
| (a :: l) f := f a + total l f

lemma total_le (h : ∀ x ∈ l, f x ≤ g x) : total l f ≤ total l g :=
begin
  induction l with a l ih,
  { exact nat.le_refl _ },
  { exact nat.add_le_add (h a (or.inl rfl)) (ih (λ x hx,h _ (or.inr hx))) }
end

lemma total_eq (h : ∀ x ∈ l, f x = g x) : total l f = total l g :=
  nat.le_antisymm (total_le (λ x hx, le_of_eq (h x hx)))
                  (total_le (λ x hx, le_of_eq (h x hx).symm))

lemma total_const (l : list A) (n : ℕ) : total l (λ _,n) = l.length*n :=
begin
  induction l with a l ih,
  { exact (nat.zero_mul n).symm },
  { change n + total l (λ _,n) = l.length.succ * n, rw [ih,nat.succ_mul,nat.add_comm] }
end

lemma total_mul (l : list A) (n : ℕ) (f : A → ℕ) :
  total l (λ x,f x*n) = total l f * n :=
begin
  induction l with a l ih,
  { exact (nat.zero_mul n).symm },
  { rw [total,total,nat.right_distrib,ih] }
end

lemma total_add (l : list A) (f g : A → ℕ) :
  total l (λ x,f x+g x) = total l f + total l g :=
begin
  induction l with a l ih,
  { refl },
  { change f a + g a + total l (λ x,f x+g x) = f a + total l f + (g a + total l g),
    rw [ih,nat.add_assoc,nat.add_assoc (f a),nat.add_left_comm (g a)] }
end

def bit (p : Prop) : ℕ := if p then 1 else 0
lemma number_total (l : list A) (p : A → Prop) :
  number l p = total l (λ x,bit (p x)) :=
begin
  unfold number, induction l with a l ih,
  { refl },
  { rw [keep,total], unfold bit at ih ⊢, by_cases ha : p a,
    { rw [if_pos ha,if_pos ha,list.length_cons,ih,nat.add_comm] },
    { rw [if_neg ha,if_neg ha,nat.zero_add,ih] } }
end

lemma swap_total (l : list A) (t : list B) (v : A → B → ℕ) :
  total l (λ x,total t (v x)) = total t (λ y,total l (λ x,v x y)) :=
begin
  induction l with a l ih,
  { change 0 = total t (λ _,0), rw [total_const,nat.mul_zero] },
  { change total t (v a) + total l (λ x,total t (v x)) =
           total t (λ y,v a y + total l (λ x,v x y)),
    rw [ih,total_add] }
end

lemma double_count (l : list A) (t : list B) (p : A → B → Prop) :
  total l (λ x,number t (p x)) = total t (λ y,number l (λ x,p x y)) :=
begin
  have e := swap_total l t (λ x y,bit (p x y)),
  simp only [number_total], exact e
end

end ds
