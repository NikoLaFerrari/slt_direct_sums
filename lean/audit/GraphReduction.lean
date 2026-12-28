/-
Exact equivalence between a product shattering n labeled queries and a
finite union cover at the two VC budgets, including zero budgets.
-/
import .GraphPadding
import .GraphProduct

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

def attainable (a b n : ℕ) :=
  ∃ (H X Y D Z W : Type) (T : H → X → Y) (U : D → Z → W),
    exactly T a ∧ exactly U b ∧ ∃ x v, spans (tensor T U) (range n) x v

def cube (a b n : ℕ) :=
  ∃ A B : finset (finset ℕ), (∀ s ∈ A, s ⊆ range n) ∧ (∀ s ∈ B, s ⊆ range n) ∧
    budget A a ∧ budget B b ∧ joined A B = (range n).powerset

lemma realize_cover (a b n : ℕ) (g : cube a b n) :
    ∃ C L : finset (finset ℕ), exactly (binary C) a ∧ exactly (binary L) b ∧
      spans (tensor (binary C) (binary L)) (range n) (λ i,(i,i)) (λ _,(ff,ff)) :=
begin
  obtain ⟨A,B,hA,hB,ha,hb,h⟩ := g,
  have E : ∅ ∈ joined A B := by rw [h];exact mem_powerset.mpr (empty_subset _),
  obtain ⟨p,hp,q,hq,F⟩ := mem_joined.mp E,
  have ep : p = ∅,
  { apply eq_empty_of_forall_not_mem, intros i hi,
    have f : i ∈ p ∪ q := mem_union.mpr (or.inl hi),
    rw [F] at f,exact not_mem_empty _ f },
  have eq : q = ∅ := by simpa [ep] using F,
  obtain ⟨C,hC,eC⟩ := exact_extension hA (ep ▸ hp) ha,
  obtain ⟨L,hL,eL⟩ := exact_extension hB (eq ▸ hq) hb,
  refine ⟨C,L,hC,hL,_⟩,
  rw [spans_iff,patterns_union],
  change joined (patterns (binary C) (range n) id (λ _,ff))
    (patterns (binary L) (range n) id (λ _,ff)) = _,
  rw [eC,eL,h]
end

theorem reduction (a b n : ℕ) : attainable a b n ↔ cube a b n :=
begin
  split,
  { rintro ⟨H,X,Y,D,Z,W,T,U,ha,hb,x,v,h⟩,
    rw [spans_iff,patterns_union] at h,
    exact ⟨_,_,contained _ _ _ _,contained _ _ _ _,
      budget_errors ha.1 _ _ _,budget_errors hb.1 _ _ _,h⟩ },
  { intro h,obtain ⟨C,L,hC,hL,g⟩ := realize_cover a b n h,
    exact ⟨_,_,_,_,_,_,binary C,binary L,hC,hL,_,_,g⟩ }
end

end graph
end ds_audit
