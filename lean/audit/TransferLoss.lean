/-
An explicit polynomial bound for a common external bit. It avoids any
lower bound on the mass of even a single external atom.
-/
import .TransferMoments

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

variables {n t u j k a : ℝ}

def charge (n u a j k : ℝ) :=
  2*a*u*(j*(n-k))-a^2*u*n*(j^2+u*j)

lemma partial_charge (hu : 0 ≤ u) (hj : 0 ≤ j) (a : ℝ) :
   2*a*u*j-a^2*u*(j^2+u*j) ≤ min j u :=
begin
  refine le_min _ _,
  { linarith only [mul_nonneg hj (sq_nonneg (a*u-1)),
      mul_nonneg (mul_nonneg (sq_nonneg a) hu) (sq_nonneg j)] },
  { linarith only [mul_nonneg hu (sq_nonneg (a*j-1)),
      mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg u)) hj] }
end

lemma charge_le (hn : 0 ≤ n) (hu : 0 ≤ u) (hj : 0 ≤ j) (hjn : j ≤ n)
    (hk : 0 ≤ k) (hkn : k ≤ n) (a : ℝ) :
    charge n u a j k ≤ n * min (min j u) (n-k) :=
begin
  have E := mul_le_mul_of_nonneg_left (partial_charge hu hj a) (sub_nonneg.mpr hkn),
  have F := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg a) hu) hk)
    (add_nonneg (sq_nonneg j) (mul_nonneg hu hj)),
  refine le_trans (show charge n u a j k ≤ (n-k)*min j u,
    by unfold charge;linarith only [E,F]) _,
  rcases le_total (min j u) (n-k) with r|r,
  { rw [min_eq_left r],
    exact mul_le_mul_of_nonneg_right (sub_le_self n hk) (le_min hj hu) },
  { rw [min_eq_right r,mul_comm n],
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hjn) (sub_nonneg.mpr hkn) }
end

lemma lift_mass (ht : 0 ≤ t) (hu : 0 ≤ u) (hi : t ≤ 2*u) :
   t^2/(64*(1+t)) ≤ u^2/(16*(1+2*u)) :=
begin
  have a : 0 < 64*(1+t) := by linarith,
  have b : 0 < 16*(1+2*u) := by linarith,
  rw [div_le_div_iff a b],
  have c : 0 ≤ 2*u+t+2*u*t := by linarith only [hu,ht,mul_nonneg hu ht],
  linarith only [mul_nonneg (sub_nonneg.mpr hi) c]
end

lemma trial_eq (hu : 0 ≤ u) (n : ℝ) (ha : a*(4*(1+2*u))=1) :
   n*(u^2/(16*(1+2*u))) =
   2*a*u*(u*n/4)-a^2*u*n*((u+u^2)+u*u) :=
begin
  have b : 0 < 16*(1+2*u) := by linarith,
  rw [←mul_div_assoc,div_eq_iff b.ne'],
  have e := congr_arg (λ w : ℝ,(w-1)^2*n*u^2) ha,
  dsimp only at e,linarith only [e]
end

end transfer
end ds_audit
