/-
A cubic identity on the nonnegative orthant. The first 4 terms are weighted squares.
-/
import .TwoPolicies

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace duo
open tab

lemma center_bound {A B C D E : ℝ}
  (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) :
  path_loss (ff,ff) A B C D E ≤ 37/200*(A+B+C+D+E)^3 :=
begin
  have ident : (200:ℝ) * (37/200*(A+B+C+D+E)^3 - path_loss (ff,ff) A B C D E) =
    (((((8*A*(2*A-4*B+C-4*D+2*E)^2 + 8*B*(2*A-B-6*C+3*D-3*E)^2) +
    (8*C*(3*A-7*B+2*C-6*D+3*E)^2 + 8*D*(5*A-3*C+4*D+2*E)^2)) +
    ((5*A*A*A + 7*A*A*B) + (7*A*A*C + (39*A*A*D + 47*A*A*E)))) +
    (((15*A*B*B + 14*A*B*C) + (70*A*B*D + (46*A*B*E + 7*A*C*C))) +
    ((14*A*C*D + 46*A*C*E) +
    (63*A*D*D + (190*A*D*E + 79*A*E*E))))) +
    ((((229*B*B*B + 23*B*B*C) +
    (359*B*B*D + (463*B*B*E + 47*B*C*C))) +
    ((38*B*C*D + 270*B*C*E) +
    (239*B*D*D + (366*B*D*E + 39*B*E*E)))) +
    (((5*C*C*C + 31*C*C*D) +
    (15*C*C*E + (15*C*D*D + 206*C*D*E))) +
    ((39*C*E*E + 109*D*D*D) +
    (383*D*D*E + (79*D*E*E + 37*E*E*E)))))),
  { simp [path_loss], ring },
  refine sub_nonneg.mp (nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 200)),
  rw [ident],
  repeat { refine add_nonneg _ _ <|>
    exact mul_nonneg (mul_nonneg (by norm_num) (by assumption)) (sq_nonneg _) <|>
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by assumption))
      (by assumption)) (by assumption) }
end

end duo

end agnostic
end ds_audit
