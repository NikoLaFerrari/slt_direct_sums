/-
Q3, the two-draw intervals needed for direct sums. Arbitrary types and arbitrary real-weight finite-support laws.
-/
import .TwoClasses
import .TwoPathTests
import .TwoSquareTests
import .TwoUpper

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

open duo

/-- Two ordered training examples in a single task. The intervals
separate the path and square from each other and every symbol value
(m-1)/(4m). The lower bounds are valid against arbitrary predictions. -/
theorem two_draw_intervals (T : H → X → Y) (x y : X)
  (cov : ∀ z, changes T z → same_part T x z ∨ same_part T y z) :
  (path T x y → bounded T (265/1536) (37/200)) ∧
  (square T x y → (∀ z, changes T z) →
    (∃ e p : Y, e ≠ p ∧ ∀ v, v=e ∨ v=p) → bounded T (63/320) (199/1000)) ∧
  ((1:ℝ)/6 < 265/1536 ∧ (37:ℝ)/200 < 3/16 ∧
    (3:ℝ)/16 < 63/320 ∧ (199:ℝ)/1000 < 1/5) :=
begin
  refine ⟨_,_,by norm_num⟩,
  { intro hp, obtain ⟨sh,repr⟩ := encode_path cov hp,
    refine ⟨_,encode_upper repr path_works⟩,
    intros F v g,
    obtain ⟨W,hw⟩ := restricted sh g, exact path_lower hw },
  { intros hs hz two, obtain ⟨sh,repr⟩ := encode_square cov hs hz two,
    refine ⟨_,encode_upper repr box_works⟩,
    intros F v g,
    obtain ⟨W,hw⟩ := restricted sh g, exact square_lower hw }
end

end agnostic
end ds_audit
