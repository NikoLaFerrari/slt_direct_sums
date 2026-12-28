/-
A cubic identity on the nonnegative orthant. The first 5 terms are weighted squares.
-/
import .TwoPolicies

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace duo
open tab

lemma leaf_bound {A B C D E : ℝ}
  (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) :
  path_loss (tt,ff) A B C D E ≤ 37/200*(A+B+C+D+E)^3 :=
begin
  have ident : (1600:ℝ) * (37/200*(A+B+C+D+E)^3 - path_loss (tt,ff) A B C D E) =
    (((((1*A*(34*A-24*B+27*C-3*D+23*E)^2 +
    1*B*(50*A-13*B-10*C+29*D+14*E)^2) +
    (1*C*(47*A-25*B+16*C-14*D+20*E)^2 +
    1*C*(A+B-6*C+25*D-20*E)^2)) +
    ((1*E*(33*A-35*B+2*C+33*D+13*E)^2 + 740*A*A*A) +
    (20*A*A*B + (42*A*A*C + 4292*A*A*D)))) +
    (((1435*A*A*E + 12*A*B*B) +
    (20*A*B*C + (332*A*B*D + 590*A*B*E))) +
    ((267*A*C*C + 4*A*C*D) +
    (1762*A*C*E + (5679*A*D*D + 2936*A*D*E))))) +
    ((((1101*A*E*E + 127*B*B*B) +
    (2*B*B*C + (42*B*B*D + 27*B*B*E))) +
    ((6*B*C*D + 36*B*C*E) + (47*B*D*D + (74*B*D*E + 2*B*E*E)))) +
    (((4*C*C*C + 36*C*C*D) + (4*C*C*E + (67*C*D*D + 4*C*D*E))) +
    ((36*C*E*E + 1896*D*D*D) +
    (2999*D*D*E + (30*D*E*E + 127*E*E*E)))))),
  { simp [path_loss], ring },
  refine sub_nonneg.mp (nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 1600)),
  rw [ident],
  repeat { refine add_nonneg _ _ <|>
    exact mul_nonneg (mul_nonneg (by norm_num) (by assumption)) (sq_nonneg _) <|>
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by assumption))
      (by assumption)) (by assumption) }
end

end duo

end agnostic
end ds_audit
