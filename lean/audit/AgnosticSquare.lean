/-
The actual direct square uses independent concept choices and a joint
input pair. The training law on pairs of inputs and labels is arbitrary.
-/
import .AgnosticGrid

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

def tensor (T : H → X → Y) (k : H × H) (p : X × X) : Y × Y :=
  (T k.1 p.1,T k.2 p.2)

lemma identifies_product (id : ∀ x, identifying T x) (p : X × X) :
    identifying (tensor T) p :=
begin
  intros i j ij, funext z, unfold tensor,
  rw [id p.1 i.1 j.1 (congr_arg prod.fst ij),
      id p.2 i.2 j.2 (congr_arg prod.snd ij)]
end

theorem square_lower (bad : ¬ ∀ x, identifying T x) (L) (v : ℝ)
  (g : guarantee (tensor T) L v) : 1/3 ≤ v :=
begin
  obtain ⟨x,hx⟩ := not_forall.mp bad,
  obtain ⟨i,hi⟩ := not_forall.mp hx,
  obtain ⟨j,hj⟩ := not_forall.mp hi,
  obtain ⟨eq,ne⟩ := not_imp.mp hj,
  have diff : ¬∀ z, T i z = T j z := λ h, ne (funext h),
  obtain ⟨z,hz⟩ := not_forall.mp diff,
  let c : bool → H := λ u, if u then j else i,
  have same : ∀ u, T (c u) x = T i x := by intro u; cases u; [exact rfl,exact eq.symm],
  let a := λ u,(T (c u) z,T i x),
  let b := λ u,(T i x,T (c u) z),
  refine anchored_grid g (x,x) (z,x) (x,z) (T i x,T i x) a b _ _ _,
  { exact λ e, hz (congr_arg prod.fst e) },
  { exact λ e, hz (congr_arg prod.snd e) },
  { intros u v, refine ⟨(c u,c v),_,_,_⟩; simp [tensor,a,b,same] }
end

/-- All inputs identify the concept iff the square has minimax excess
at most 1/4. Otherwise every one-sample learner pays at least 1/3.
These are statements about all finite laws on the product space. -/
theorem square_test (T : H → X → Y) [nonempty H] :
    ((∀ x, identifying T x) ↔ ∃ L, guarantee (tensor T) L (1/4)) ∧
    ((¬ ∀ x, identifying T x) → ∀ L v, guarantee (tensor T) L v → 1/3 ≤ v) :=
begin
  refine ⟨⟨_,_⟩,λ bad,square_lower bad⟩,
  { intro id, exact ⟨_,guarantee_quarter (single_partition (λ p _,identifies_product id p))⟩ },
  { rintro ⟨L,hL⟩, by_contra bad, linarith only [square_lower bad L _ hL] }
end

end agnostic
end ds_audit
