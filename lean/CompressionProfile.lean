/-
Choosing a word witness of minimum total letter sum gives a downset
while preserving the alphabet, support, and all projection bounds.
-/
import .Shifts
noncomputable theory
namespace ds
namespace profile
open records marks
local attribute [instance] classical.prop_decidable
variables {I B : Type} {L : list (I → ℕ)} {i : I} {P : I → Prop}
          {b : (I → Prop) → ℕ} {u : I → ℕ} {n a c : ℕ}

lemma total_strict {l : list B} {f g : B → ℕ} {x : B}
  (h : ∀ t,f t ≤ g t) (hx : x ∈ l) (lt : f x < g x) :
  total l f < total l g :=
begin
  induction l with y l ih,
  { cases hx },rw [total,total],cases hx with e e,
  { subst x,exact lt_of_lt_of_le (nat.add_lt_add_right lt _) (nat.add_le_add_left (total_le (λ a ha,h a)) _) },
  { exact lt_of_le_of_lt (nat.add_le_add_right (h y) _) (nat.add_lt_add_left (ih e) _) }
end

def weight (s : list I) (L : list (I → ℕ)) := total L (total s)

lemma weight_drop (s : list I) (hi : i ∈ s) (hu : u ∈ L)
  (lt : c < a) (m : moves L i a c u) :
  weight s (L.map (shift L i a c)) < weight s L :=
begin
  have eq : ∀ t : list (I → ℕ),weight s (t.map (shift L i a c)) =
        total t (λ v,total s (shift L i a c v)),
  { intro t,induction t with v t ih,
    { refl },
    { unfold weight at *, rw [list.map_cons,total,total,ih] } },
  rw eq,refine total_strict _ hu _,
  { intro v,exact total_le (λ j hj,shift_le lt _ _ _ _) },
  { apply total_strict (shift_le lt L u i) hi,
    change shift L i a c u i < u i,rw [changed m,put_self,m.1],exact lt }
end

lemma full_down (s : list I) (all : ∀ j,j ∈ s)
  (h : ∀ v : I → ℕ,v ∈ L → ∀ j : I,∀ k : ℕ,k < v j → put v j k ∈ L) :
  downset L :=
begin
  intros v w hv hw,
  have aux : ∀ t : list I,∃ r : I → ℕ,r ∈ L ∧ (∀ j ∈ t,r j = w j) ∧ ∀ j,w j ≤ r j,
  { intro t,induction t with j t ih,
    { exact ⟨v,hv,λ _ e,false.elim e,hw⟩ },
    cases ih with r hr, by_cases eq : w j = r j,
    { refine ⟨r,hr.1,_,hr.2.2⟩,intros k hk,cases hk with e e,
      { subst k,exact eq.symm },{ exact hr.2.1 _ e } },
    refine ⟨put r j (w j),h _ hr.1 j _ (lt_of_le_of_ne (hr.2.2 j) eq),_,_⟩,
    { intros k hk,by_cases kj : k = j,
      { subst k,exact put_self _ _ _ },
      { rw put_ne _ _ kj,exact hr.2.1 k (or.resolve_left hk kj) } },
    { intro k,by_cases kj : k = j,
      { subst k,rw put_self }, { rw put_ne _ _ kj,exact hr.2.2 k } } },
  cases aux s with r hr,have e : r = w := funext (λ j,hr.2.1 _ (all j)),
  exact e ▸ hr.1
end

lemma lower_words (fin : listed I) (h : witness b n L) (hp : padded P L) :
  ∃ D,witness b n D ∧ supported P D ∧ downset D :=
begin
  cases fin with s hs,
  cases minimum (weight s) (λ t,witness b n t ∧ supported P t) _ (mask_words h hp) with D hd,
  refine ⟨D,hd.1.1,hd.1.2,full_down s hs _⟩,
  intros v hv j k lt,by_contra no,
  have l := shift_witness hd.1.1 hd.1.2 j lt,
  have m : moves D j (v j) k v := ⟨rfl,no⟩,
  exact (not_lt_of_ge (hd.2 _ l)) (weight_drop s (hs j) hv lt m)
end

end profile

open profile records

/-- For any finite family of independent record tasks, all minimum
widths are monotone and are witnessed by finite downsets with every
projection bounded by the appropriate subproduct width. Positions
outside the product being witnessed are fixed to letter zero. -/
theorem compression_profile {I : Type} (fin : listed I)
  {A X : I → Type} (f : Π i,A i → X i) (T : Π i,list (A i) → Prop)
  (z : Π i,A i) (valid : base T z) (b : (I → Prop) → ℕ)
  (optimal : ∀ P,least (bounded (subquery f P) (subtask T P)) (b P)) :
  b (λ _,false) = 1 ∧
  (∀ P Q : I → Prop,(∀ i,P i → Q i) → b P ≤ b Q) ∧
  ∀ P,∃ D,witness b (b P) D ∧ supported P D ∧ downset D :=
begin
  refine ⟨nat.le_antisymm ((optimal _).2 _ (empty_product T f))
            (positive valid (optimal _).1),
          λ P Q h,(optimal P).2 _ (monotone valid h (optimal Q).1),_⟩,
  intro P,have best := optimal P, generalize eq : b P = w,
  rw eq at best, cases w with m,
  { exact false.elim (nat.not_succ_le_zero _ (positive valid best.1)) },
  { cases on_subset valid P fin (λ Q,(optimal Q).1) (forbid best) with l hl,
    exact lower_words fin hl.1 hl.2 }
end

end ds
