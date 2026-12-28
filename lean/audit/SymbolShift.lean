/-
A shifted vector reduces the deterministic first-valid bound to the one-sample palette inequality.
-/
import .SymbolPrior

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace symbol
open duo

variables [fintype Z] [nonempty Z]

lemma alpha_mul {m : ℝ} (pos : 0 < m) : alpha m * (4*m) = m-1 :=
by unfold alpha; exact div_mul_cancel _ (by linarith)

lemma movable {m M t : ℝ} (ht : 0 ≤ t) (sm : t ≤ M) (big : 3 ≤ m) :
  m*t^2*(M^2-t^2) ≤ alpha m*m^2*M^3*t :=
begin
  have pm : 0 < m := by linarith only [big],
  have hm := ht.trans sm,
  have A : 4*t*(M^2-t^2) ≤ (m-1)*M^3,
  { have B := mul_nonneg (sq_nonneg (M-2*t)) (add_nonneg hm ht),
    have C := mul_nonneg (sq_nonneg M) (sub_nonneg.mpr sm),
    have D := mul_le_mul_of_nonneg_right big (pow_nonneg hm 3),
    linarith only [B,C,D] },
  have g := mul_le_mul_of_nonneg_left A (mul_nonneg pm.le ht),
  have E := congr_arg (λ z:ℝ,z*m*M^3*t) (alpha_mul pm),
  dsimp only at E,
  linarith only [g,E]
end

lemma shift {M t : ℝ} (w : Z → ℝ) (a : Z) (total : ∑ j,w j = M-t)
    (ht : 0 ≤ t) (sm : t ≤ M) (big : 3 ≤ n Z) :
  M^2*w a - (M+t)*∑ j,(w j)^2 ≤ alpha (n Z)*M^3 :=
begin
  let m := n Z,
  let c := m*(M+t),
  let p := λ j, c*w j + t^2,
  have mult : ∀ b : ℝ, (∑ _j : Z, b) = m*b := by intro b; simp [m,n,fintype.card],
  have tm : ∑ j,p j = m*M^2,
  { dsimp only [p], rw [finset.sum_add_distrib,← finset.mul_sum,mult,total],
    dsimp only [c], ring },
  have tsum : ∑ j,(p j)^2 = c^2*(∑ j,(w j)^2)+2*c*t^2*(M-t)+m*t^4,
  { have eq : ∀ j, (p j)^2 = c^2*(w j)^2+2*c*t^2*w j+t^4,
    { intro j, dsimp only [p], ring },
    simp_rw [eq], rw [finset.sum_add_distrib,finset.sum_add_distrib,
      ← finset.mul_sum,← finset.mul_sum,total,mult] },
  have pal := palette_bound p (m*M^2) a tm,
  rw [tsum] at pal,
  have plus : 0 ≤ M+t := add_nonneg (ht.trans sm) ht,
  rcases plus.eq_or_lt with z|pos,
  { have hz : M=0 := by linarith only [z,sm,ht],
    have tz : t=0 := by linarith only [z,sm,ht],
    simp [hz,tz] },
  have mp : 0 < m := npos Z,
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos mp 2) pos),
  dsimp only [p,c,m] at pal ⊢,
  rw [show (fintype.card Z:ℝ) = n Z,from rfl] at pal,
  linarith only [pal,movable ht sm big]
end

end symbol

end agnostic
end ds_audit
