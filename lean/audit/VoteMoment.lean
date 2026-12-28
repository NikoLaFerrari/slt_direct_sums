/-
Bounds on the gain from using a valid observation instead of uniform filling.
There is no need to evaluate the expected largest count.
-/
import .VotePair

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I Z : Type} [fintype I] [nonempty I] [fintype Z] [nonempty Z]

def covariance (I : Type) [fintype I] [nonempty I] (w : Z → ℝ) :=
  avg (samples (flat Z)) (λ x : I → Z,total w x * w (modal x))

lemma cov_sum (I : Type) [fintype I] [nonempty I] (w : Z → ℝ) :
   covariance I w = ∑ i : I,corr w i :=
begin
  simp only [covariance,sparse.total,sum_mul],
  exact avg_sum (λ i (x : I → Z),w (x i)*w (modal x))
end

lemma cov_half (hn : 1 < len I) {w : Z → ℝ} (h : avg (flat Z) w=0) :
   2*covariance I w ≤ len I*moment w :=
by rw [cov_sum]; exact pair_sum hn (λ i j g,corr_pair h g)

lemma cov_test (I : Type) [fintype I] [nonempty I] {w : Z → ℝ} (h : avg (flat Z) w=0)
    (k : ℝ) : 0 ≤ len I*moment w - 2*k*covariance I w + k^2*moment w :=
begin
  let p := (samples (flat Z) : (I → Z) → ℝ),
  have hp := uniform_words I Z,
  have B : avg p (λ _,0) ≤ avg p (λ x : I → Z,
     (total w x)^2 - 2*k*(total w x*w (modal x)) + k^2*(w (modal x))^2) :=
    avg_le hp (λ x,by linarith only [sq_nonneg (total w x-k*w (modal x))]),
  have s : avg p (λ x : I → Z, (total w x)^2) = len I*moment w :=
    by dsimp only [p]; rw [total_square (flat_law Z) w,h]; norm_num [moment],
  have m : avg p (λ x : I → Z,w (modal x)^2) = moment w :=
    mode_moment I (λ a,w a^2),
  rw [avg_const hp,avg_add,avg_sub,avg_scale,avg_scale,s,m] at B, exact B
end

lemma cov_coeff {N M C : ℝ} (hn : 1 < N) (hm : 0 ≤ M) (hc : 2*C ≤ N*M)
    (e : ∀ k : ℝ, 0 ≤ N*M-2*k*C+k^2*M) :
    ∃ c : ℝ,1/2 ≤ c ∧ c ≤ 1 ∧ N*(1-c)^2 ≤ 1 ∧ N*c*M ≤ N*M-C :=
begin
  by_cases ne : C ≤ 0,
  { exact ⟨1,by norm_num,le_refl _,by simp,by linarith⟩ },
  have n : 0 < N := zero_lt_one.trans hn,
  have h : 0 < N*M := by linarith,
  have m : 0 < M := pos_of_mul_pos_right h n.le,
  let k := C/(N*M),
  have he : k*(N*M)=C := div_mul_cancel _ h.ne',
  have hk : 0 ≤ k := div_nonneg (le_of_not_ge ne) h.le,
  have hl : k ≤ 1/2 := (div_le_iff h).mpr (by linarith),
  have hw : N*k^2 ≤ 1,
  { have E := e (N*k), rw [←he] at E,
    apply le_of_mul_le_mul_left _ h,
    linarith only [E] },
  refine ⟨1-k,by linarith only [hl],by linarith only [hk],_,_⟩,
  { rwa [sub_sub_cancel] },
  { linarith only [he] }
end

theorem gain_coeff (hn : 1 < len I) {w : Z → ℝ} (h : avg (flat Z) w=0) :
    ∃ c : ℝ, 1/2 ≤ c ∧ c ≤ 1 ∧ len I*(1-c)^2 ≤ 1 ∧
      len I*c*moment w ≤ len I*moment w - covariance I w :=
cov_coeff hn (sum_nonneg (λ a _, mul_nonneg ((flat_law Z).1 a) (sq_nonneg (w a))))
  (cov_half hn h) (cov_test I h)

end mode

end agnostic
end ds_audit
