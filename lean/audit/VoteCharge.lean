/-
Evaluate the averaged gain on samples with one valid name.
The sum ranges over the possible positions of that observation.
-/
import .VoteMoment

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I Z : Type} [fintype I] [nonempty I] [fintype Z] [nonempty Z]

def mean (w : Z → ℝ) := avg (flat Z) w

def deviation (w : Z → ℝ) (a : Z) := w a-mean w

def variance (w : Z → ℝ) := ∑ a,deviation w a^2

lemma centered (w : Z → ℝ) : avg (flat Z) (deviation w) = 0 :=
by change avg (flat Z) (λ a,w a-mean w) = 0; rw [avg_sub,avg_const (flat_law Z)]; exact sub_self _

lemma center_sum (w : Z → ℝ) : ∑ a,deviation w a=0 :=
by rw [←flat_scale,centered,mul_zero]

lemma var_moment (w : Z → ℝ) : variance w = len Z*moment (deviation w) :=
  (flat_scale (λ a,deviation w a^2)).symm

lemma var_nonnegative (w : Z → ℝ) : 0 ≤ variance w :=
  sum_nonneg (λ a _,sq_nonneg _)

def credit (w : Z → ℝ) (i : I) (y : I → Z) := w (y i)*(w (y i)-w (modal y))

lemma credit_term (w : Z → ℝ) (i : I) (y : I → Z) :
   credit w i y = (deviation w (y i))^2 - deviation w (y i)*deviation w (modal y) +
      mean w * (deviation w (y i)-deviation w (modal y)) :=
by unfold credit deviation; ring

lemma average_credit (w : Z → ℝ) (i : I) :
    avg (samples (flat Z)) (credit w i) =
    moment (deviation w) - corr (deviation w) i :=
begin
  have E : credit w i = λ y : I → Z, (deviation w (y i))^2 -
      deviation w (y i)*deviation w (modal y) +
      mean w * (deviation w (y i)-deviation w (modal y)) := funext (credit_term w i),
  rw [E,avg_add,avg_sub,avg_scale,avg_sub,single_avg (flat_law Z) i (λ a,deviation w a^2),
    single_avg (flat_law Z) i (deviation w),mode_moment I (deviation w),
    sub_self,mul_zero,add_zero], refl
end

def improvement (I : Type) [fintype I] [nonempty I] (w : Z → ℝ) :=
  len Z * ∑ i : I,avg (samples (flat Z)) (credit w i)

lemma improvement_eq (I : Type) [fintype I] [nonempty I] (w : Z → ℝ) :
   improvement I w = len Z * (len I*moment (deviation w) - covariance I (deviation w)) :=
by unfold improvement; simp_rw [average_credit]; rw [sum_sub_distrib,name_sum,cov_sum]

theorem improvement_bound (hn : 1 < len I) (w : Z → ℝ) :
    ∃ c : ℝ, 1/2 ≤ c ∧ c ≤ 1 ∧ len I*(1-c)^2 ≤ 1 ∧ len I*c*variance w ≤ improvement I w :=
begin
  obtain ⟨c,l,u,v,g⟩ := gain_coeff hn (centered w),
  refine ⟨c,l,u,v,_⟩,
  rw [improvement_eq,var_moment,mul_left_comm],
  exact mul_le_mul_of_nonneg_left g (len_pos Z).le
end

end mode

end agnostic
end ds_audit
