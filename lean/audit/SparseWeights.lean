/-
Q2, means and second moments of the two charges in the sparse estimate.
-/
import .SparseRows

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace sparse

variables {J E I : Type} [fintype J] [fintype E] [fintype I]

variables {q : row J E → ℝ}

def left_pay (q : row J E → ℝ) (w : J → ℝ) (sign : bool) (j : J) :=
  if sign then A q j + w j*B q j else A q j
def right_pay (q : row J E → ℝ) (w : J → ℝ) (sign : bool) (j : J) :=
  if sign then B q j else B q j + w j*A q j
def value (q : row J E → ℝ) (w : J → ℝ) (sign : bool) : row J E → ℝ :=
  pair_fun (left_pay q w sign) (right_pay q w sign)

def moment (q : row J E → ℝ) (w : J → ℝ) (j : J) :=
  A q j^2 + B q j^2 + w j*A q j*B q j

lemma mean_eq (w : J → ℝ) (sign : bool) :
  len J * avg q (value q w sign) = ∑ j, moment q w j :=
begin
  unfold avg, rw [sum_row],
  have h : (∑ x, q (ext x)*value q w sign (ext x)) = 0 :=
    sum_eq_zero (λ x _, mul_zero _),
  rw [h,add_zero,mul_sum], apply sum_congr rfl, intros j hj,
  change len J * (q (a j)*left_pay q w sign j + q (b j)*right_pay q w sign j) = _,
  cases sign; simp [left_pay,right_pay,A,B,moment]; ring
end

lemma same_mean (hd : 0 < len J) (w : J → ℝ) (s t : bool) :
  avg q (value q w s) = avg q (value q w t) :=
mul_left_cancel₀ hd.ne' ((mean_eq w s).trans (mean_eq w t).symm)

lemma mass_eq :
  (∑ j, size q j) = len J*retained q :=
by simp_rw [size_eq]; rw [← mul_sum]; refl

def clipped (q : row J E → ℝ) (j : J) := cap_wt (size q j)

lemma clipped_mean (hd : 0 < len J) (s : bool) :
  4/3*retained q-3/5 ≤ avg q (value q (clipped q) s) :=
begin
  apply le_of_mul_le_mul_left _ hd,
  rw [mean_eq],
  have he : len J * (4/3*retained q-3/5) = ∑ j, (4/3*size q j-3/5),
  { rw [sum_sub_distrib,← mul_sum,mass_eq,sum_const,card_univ,nsmul_eq_mul],
    unfold len, ring },
  rw [he], exact sum_le_sum (λ j _,cap_lower (A q j) (B q j))
end

lemma full_mean (hd : 0 < len J) (s : bool) :
  3/2*retained q - 3/4 ≤ avg q (value q (λ _, 1) s) :=
begin
  apply le_of_mul_le_mul_left _ hd, rw [mean_eq],
  have he : len J * (3/2*retained q-3/4) = ∑ j, (3/2*size q j-3/4),
  { rw [sum_sub_distrib,← mul_sum,mass_eq,sum_const,card_univ,nsmul_eq_mul],
    unfold len, ring },
  rw [he], apply sum_le_sum, intros j hj, unfold size moment,
  linarith only [sq_nonneg (A q j-B q j), sq_nonneg (A q j+B q j-1)]
end

lemma clipped_var (hd : 0 < len J) (hq : law q) :
  avg q (λ x,(value q (clipped q) tt x-value q (clipped q) ff x)^2) ≤ 1/4 :=
begin
  have bound : len J * avg q (λ x,(value q (clipped q) tt x-value q (clipped q) ff x)^2) ≤
    ∑ j, size q j/4,
  { unfold avg, rw [sum_row],
    have he : (∑ x, q (ext x)*(value q (clipped q) tt (ext x)-
                                   value q (clipped q) ff (ext x))^2) = 0,
    { apply sum_eq_zero, intros x hx, change q _ * ((0:ℝ)-0)^2 = 0, ring },
    rw [he,add_zero,mul_sum], apply sum_le_sum, intros j hj,
    let w := clipped q j,
    change len J * (q (a j)*((A q j+w*B q j)-A q j)^2 +
      q (b j)*(B q j-(B q j+w*A q j))^2) ≤ size q j/4,
    refine le_trans (le_of_eq _) (cap_variance (A_nn hq j) (B_nn hq j)),
    change _ = w^2*A q j*B q j*(A q j+B q j),
    unfold A B, ring },
  rw [← sum_div,mass_eq] at bound,
  apply le_of_mul_le_mul_left _ hd,
  linarith only [bound,mul_le_mul_of_nonneg_left (retained_le hq) hd.le]
end
end sparse
end ds_audit
