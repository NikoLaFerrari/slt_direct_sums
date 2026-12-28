/-
The two-moment obstruction at an arbitrary external mass q ≤ 1/2. No
small-probability event is absorbed into an unscaled absolute error.
-/
import .TransferLoss

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

variables {I Z : Type} [fintype Z] [fintype I] {p : Z → ℝ} {A B : Z → Prop}

lemma leading (hp : law p) (hn : 2 ≤ len I) (hq : avg p (flag A) ≤ 1/2)
    (nest : ∀ z,B z → A z) :
    (len I*avg p (flag B))*len I/4 ≤
      avg (samples p) (λ z : I → Z,count B z*(len I-count A z)) :=
begin
  rw [cross_total hp nest],
  have g : len I/4 ≤ (len I-1)*(1-avg p (flag A)),
  { have E := mul_le_mul_of_nonneg_left (sub_le_sub_left hq (1:ℝ))
      (show 0 ≤ len I-1,by linarith),
    linarith only [hn,E] },
  have n : 0 ≤ len I := by linarith,
  have k := mul_le_mul_of_nonneg_left g (mul_nonneg n (freq hp B).1),
  linarith only [k]
end

lemma paid (hp : law p) (hn : 2 ≤ len I) (hq : avg p (flag A) ≤ 1/2)
    (nest : ∀ z,B z → A z) {u : ℝ} (mass : u=len I*avg p (flag B)) :
    u^2/(16*(1+2*u)) ≤
      avg (samples p) (λ z : I → Z,min (min (count B z) u) (len I-count A z)) :=
begin
  have n : 0 < len I := by linarith,
  have hu : 0 ≤ u := by rw [mass];exact mul_nonneg n.le (freq hp B).1,
  let a := 1/(4*(1+2*u)),
  have d : 0 < 4*(1+2*u) := by linarith,
  have ha : 0 ≤ a := div_nonneg zero_le_one d.le,
  have ea : a*(4*(1+2*u))=1 := div_mul_cancel _ d.ne',
  refine le_of_mul_le_mul_left _ n,
  rw [trial_eq hu (len I) ea,←avg_scale],
  refine le_trans _ (avg_le (sample_law hp) (λ z : I → Z,charge_le n.le hu
    (count_bounds B z).1 (count_bounds B z).2 (count_bounds A z).1 (count_bounds A z).2 a)),
  unfold charge, rw [avg_sub,avg_scale,avg_scale,avg_add,avg_scale,show avg (samples p) (count B : (I → Z) → ℝ)=u,from (total_mean hp (flag B)).trans mass.symm],
  refine sub_le_sub _ _,
  { have L := leading hp hn hq nest,rw [←mass] at L,
    exact mul_le_mul_of_nonneg_left L (mul_nonneg (mul_nonneg (by norm_num) ha) hu) },
  { have U := @count_moment I Z _ _ p hp B,rw [←mass] at U,
    exact mul_le_mul_of_nonneg_left (add_le_add_right U _)
      (mul_nonneg (mul_nonneg (sq_nonneg a) hu) n.le) }
end

theorem heavy_bound (hp : law p) (hn : 2 ≤ len I) (hq : avg p (flag A) ≤ 1/2)
    (nest : ∀ z,B z → A z) (big : avg p (flag A) ≤ 2*avg p (flag B)) :
    (len I*avg p (flag A))^2/(64*(1+len I*avg p (flag A))) ≤
      avg (samples p) (λ z : I → Z,min (min (count B z) (len I*avg p (flag B))) (len I-count A z)) :=
begin
  have n : 0 ≤ len I := by linarith,
  refine le_trans (lift_mass (mul_nonneg n (freq hp A).1)
    (mul_nonneg n (freq hp B).1) _) (paid hp hn hq nest rfl),
  linarith only [mul_le_mul_of_nonneg_left big n]
end

end transfer
end ds_audit
