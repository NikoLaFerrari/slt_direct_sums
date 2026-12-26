/-
Only a common input mark at each position is needed, including when
several occurrences have the same track. We use the total preorder of
functional dependence on the surviving tuples.
-/
import .AllSites
noncomputable theory
namespace ds
namespace symbols
local attribute [instance] classical.prop_decidable

variables {I W L : Type}

def fits (R : I → I → W → W → Prop) (z : I → W) :=
  ∀ i j,i ≠ j → R i j (z i) (z j)

def forces (R : I → I → W → W → Prop) (i j : I) :=
  ∀ x y, fits R x → fits R y → x i = y i → x j = y j

lemma leading {R : I → I → W → W → Prop}
  (h : ∀ i j,i ≠ j → one_way (R i j)) (fin : listed I) (o : I) :
  ∃ i,∀ j,forces R i j :=
begin
  have cmp : ∀ i j,forces R i j ∨ forces R j i,
  { intros i j, by_cases ij : i = j,
    { subst j,exact or.inl (λ x y a b e,e) },
    cases h i j ij with f g,
    { left,intros x y u v e,
      have s := u i j ij,rw e at s,exact f _ _ _ s (v i j ij) },
    { right,intros x y u v e,
      have s := u i j ij,rw e at s,exact g _ _ _ s (v i j ij) } },
  have tr : ∀ i j k,forces R i j → forces R j k → forces R i k :=
    λ i j k a b x y u v e,b x y u v (a x y u v e),
  have aux : ∀ l : list I,∃ i,∀ j ∈ l,forces R i j,
  { intro l, induction l with a l ih,
    { exact ⟨o,λ _ h,false.elim h⟩ },
    cases ih with i hi,cases cmp a i with u v,
    { refine ⟨a,_⟩,intros j hj,cases hj with e e,
      { subst j,exact λ x y p q h,h },{ exact tr _ _ _ u (hi _ e) } },
    { refine ⟨i,_⟩,intros j hj, cases hj with e e,
      { subst j,exact v },{ exact hi _ e } } },
  cases fin with l hl,cases aux l with i hi,exact ⟨i,λ j,hi j (hl j)⟩
end

def admits (S : list W) (lab : I → W → L) (R : I → I → W → W → Prop)
  (u : I → L) :=
  ∃ z, fits R z ∧ (∀ i,z i ∈ S) ∧ (∀ i,lab i (z i) = u i)

lemma list_bound {R : I → I → W → W → Prop}
  (h : ∀ i j,i ≠ j → one_way (R i j)) (fin : listed I) (o : I) (w₀ : W)
  (S : list W) (lab : I → W → L) (l : list (I → L)) (hl : simple l)
  (survive : ∀ u ∈ l,admits S lab R u) :
  l.length ≤ S.length :=
begin
  cases leading h fin o with i hi,
  let g : (I → L) → W := λ u,if e : u ∈ l then classical.some (survive u e) i
                          else w₀,
  apply hl.inject g,
  { intros u hu v hv e,dsimp [g] at e,rw [dif_pos hu,dif_pos hv] at e,
    have pu := classical.some_spec (survive u hu),
    have pv := classical.some_spec (survive v hv),
    funext j,rw [←pu.2.2 j,←pv.2.2 j,hi j _ _ pu.1 pv.1 e] },
  { intros u hu,dsimp [g],rw dif_pos hu, exact (classical.some_spec (survive u hu)).2.1 i }
end

end symbols
end ds
