/-
Every pair of distinct positions bounds its combined covariance with the mode.
Summing over pairs gives a factor one half, including at sample size three.
-/
import .VoteSymmetry

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I Z : Type} [fintype I] [nonempty I] [fintype Z] [nonempty Z]

def stable (F : (I → Z) → Z) : Prop :=
  ∀ π : equiv.perm Z,∀ x,F (π ∘ x) = π (F x)

lemma cross_average (w : Z → ℝ) {F G : (I → Z) → Z} (hF : stable F) (hG : stable G) :
   avg (samples (flat Z)) (λ x : I → Z, cross w (F x) (G x)) =
     avg (samples (flat Z)) (λ x : I → Z,w (F x) * w (G x)) :=
begin
  unfold cross,
  rw [avg_commute (samples (flat Z)) (flat (equiv.perm Z))
    (λ x : I → Z, λ π,w (π (F x))*w (π (G x)))],
  have E : ∀ π : equiv.perm Z,
    avg (samples (flat Z)) (λ x : I → Z, w (π (F x))*w (π (G x))) =
      avg (samples (flat Z)) (λ x : I → Z,w (F x)*w (G x)),
  { intro π, simp_rw [←hF π,←hG π], exact perm_words π (λ y,w (F y)*w (G y)) },
  simp_rw [E,avg_const (flat_law _)]
end

def corr (w : Z → ℝ) (i : I) :=
   avg (samples (flat Z)) (λ x : I → Z,w (x i)*w (modal x))

def moment (w : Z → ℝ) := avg (flat Z) (λ a,w a^2)

lemma corr_pair {w : Z → ℝ} (h : avg (flat Z) w=0) {i j : I} (ne : i≠j) :
   corr w i + corr w j ≤ moment w :=
begin
  have B : avg (samples (flat Z)) (λ x : I → Z,
        cross w (x i) (modal x) + cross w (x j) (modal x)) ≤
      avg (samples (flat Z)) (λ x : I → Z,cross w (x i) (x i) + cross w (x i) (x j)) :=
    avg_le (uniform_words I Z) (λ x,cross_triangle w (x i) (x j) (modal x)),
  have r : stable (modal : (I → Z) → Z) := λ π x, modal_rename π.injective x,
  have e : ∀ i : I, stable (λ x : I → Z,x i) := λ i π x,rfl,
  rw [avg_add,avg_add,cross_average w (e i) r,cross_average w (e j) r,
    cross_average w (e i) (e i),cross_average w (e i) (e j)] at B,
  dsimp only at B,
  have C : avg (samples (flat Z)) (λ x : I → Z,w (x i)*w (x i)) = moment w :=
    by simp_rw [←pow_two]; exact single_avg (flat_law Z) i (λ a,w a^2),
  rw [C,twice_avg (flat_law Z) ne w,h] at B, norm_num at B, exact B
end

lemma pair_sum (hn : 1 < len I) {a : I → ℝ} {M : ℝ} (h : ∀ i j,i≠j → a i + a j ≤ M) :
    2 * ∑ i,a i ≤ len I * M :=
begin
  have e : ∀ i, (len I-2)*a i+∑ j,a j ≤ (len I-1)*M,
  { intro i,
    have b : ∑ j : I,(a i+a j) ≤ ∑ j : I,(M + if i=j then 2*a i-M else 0),
    { refine sum_le_sum _,
      intros j hj, split_ifs with g,
      { subst j, linarith },
      { rw [add_zero], exact h i j g } },
    rw [sum_add_distrib,sum_add_distrib,name_sum,name_sum] at b,
    simp only [sum_ite_eq,mem_univ,if_true] at b, linarith only [b] },
  have A := sum_le_sum (λ i (_:i∈univ),e i),
  dsimp only at A,
  rw [sum_add_distrib,←mul_sum,name_sum,name_sum] at A,
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hn), linarith only [A]
end

end mode

end agnostic
end ds_audit
