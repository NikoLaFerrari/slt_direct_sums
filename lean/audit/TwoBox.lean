/-
A cubic identity on the nonnegative orthant. The first 6 terms are weighted squares.
-/
import .TwoPolicies

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace duo
open tab

lemma box_bound {A B C D : ℝ}
  (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
  box_loss (ff,ff) A B C D ≤ 199/1000*(A+B+C+D)^3 :=
begin
  have ident : (81000:ℝ) * (199/1000*(A+B+C+D)^3 - box_loss (ff,ff) A B C D) =
    ((((40*A*(2*A-15*B+15*C-63*D)^2 +
    (40*A*(19*A-31*B-18*C+38*D)^2 +
    40*B*(16*A-9*B-40*C-11*D)^2)) +
    (40*C*(41*A-34*B-12*C-19*D)^2 +
    (40*C*(12*A-23*B-16*C+46*D)^2 + 40*D*(2*A+B+13*C-49*D)^2))) +
    ((1519*A*A*A + (6637*A*A*B + 317*A*A*C)) +
    ((517*A*A*D + 12437*A*B*B) + (11874*A*B*C + 48274*A*B*D)))) +
    (((117*A*C*C + (114*A*C*D + 1677*A*D*D)) +
    (93879*B*B*B + (33157*B*B*C + 283397*B*B*D))) +
    ((3277*B*C*C + (12434*B*C*D + 209437*B*D*D)) +
    ((119*C*C*C + 1237*C*C*D) + (237*C*D*D + 1079*D*D*D))))),
  { simp [box_loss], ring },
  refine sub_nonneg.mp (nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 81000)),
  rw [ident],
  repeat { refine add_nonneg _ _ <|>
    exact mul_nonneg (mul_nonneg (by norm_num) (by assumption)) (sq_nonneg _) <|>
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by assumption))
      (by assumption)) (by assumption) }
end

end duo

end agnostic
end ds_audit
