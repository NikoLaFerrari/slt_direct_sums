/-
Choose the heavy symbol uniformly among three names.
The sum of correct-decision likelihoods is at most the recurrence output.
-/
import .WitnessTree
import .VoteUniform

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {a L : ℝ} {I : Type} [fintype I]

def uneven (a : ℝ) (i j : tri) := heavy a i j/(a+2)

lemma uneven_law (h : 1 ≤ a) (i : tri) : law (uneven a i) :=
begin
  have p : 0 < a+2 := by linarith,
  refine ⟨λ j, div_nonneg _ p.le, _⟩,
  { unfold heavy, split_ifs; linarith },
  { rw [tri_sum], unfold uneven,
    rw [←add_div,←add_div,div_eq_iff p.ne'],
    rcases i with _|(_|_); simp [heavy]; ring }
end

def right_mass (a : ℝ) (i : tri) (F : (I → tri) → tri) :=
   avg (samples (uneven a i)) (λ x,spike i (F x))

lemma uneven_cost [nonempty I] (h : 1 ≤ a) (i : tri) (F : (I → tri) → tri) :
   rule_cost (uneven a i) i F = ((a-1)/(a+2))*(1-right_mass a i F) :=
begin
  have hp : law (samples (uneven a i) : (I → tri) → ℝ) := sample_law (uneven_law h i),
  have E : ∀ j,uneven a i i - uneven a i j = ((a-1)/(a+2))*(1-spike i j),
  { intro j, by_cases e : j=i,
    { simp [spike,e] },
    { simp [uneven,heavy,spike,e,sub_div] } },
  have g : avg (samples (uneven a i)) (λ x,uneven a i i-uneven a i (F x)) =
     ((a-1)/(a+2))*(1-right_mass a i F),
  { simp_rw [E],
    rw [avg_scale,avg_sub,avg_const hp], refl },
  rw [avg_sub,avg_const hp] at g, exact g
end

lemma uneven_samples (a : ℝ) (i : tri) (x : I → tri) :
   samples (uneven a i) x = samples (heavy a i) x / (a+2)^fintype.card I :=
by unfold samples uneven; rw [prod_div_distrib,prod_const,card_univ]

lemma total_right (a : ℝ) (F : (I → tri) → tri) :
    (∑ i,right_mass a i F) = ∑ x, samples (uneven a (F x)) x :=
begin
  unfold right_mass avg, rw [sum_comm],
  refine sum_congr rfl _,
  intros x _, simp [spike], rcases e : F x with _|(_|_); simp
end

lemma chosen (a : ℝ) (j : tri) (x : I → tri) :
    samples (heavy a j) x ≤ pot a 1 1 1 x :=
begin
  unfold pot ceiling3, simp only [one_mul],
  rcases j with _|(_|_),
  { exact le_max_left _ _ },
  { exact (le_max_right _ _).trans (le_max_right _ _) },
  { exact (le_max_left _ _).trans (le_max_right _ _) }
end

local attribute [-instance] fin.decidable_eq decidable_eq_of_subsingleton

lemma max_right {n : ℕ} (h : 1 ≤ a) (F : (fin n → tri) → tri) :
   (∑ i,right_mass a i F) ≤ bill a n 1 1 1 / (a+2)^n :=
begin
  rw [total_right], simp_rw [uneven_samples,fintype.card_fin],
  unfold bill, rw [sum_div],
  exact sum_le_sum (λ x _,div_le_div_of_le (pow_nonneg (by linarith : 0 ≤ a+2) _) (chosen _ _ _))
end

theorem prior_cost {n : ℕ} [nonempty (fin n)] (h : 1 ≤ a) (lim : cap_mode (fin n) tri L) :
   ((a-1)/(a+2))*(3-bill a n 1 1 1/(a+2)^n) ≤ 3*L :=
begin
  let F : (fin n → tri) → tri := modal,
  have g : ∀ i,((a-1)/(a+2))*(1-right_mass a i F) ≤ L :=
    λ i,(uneven_cost h i F).symm.le.trans (lim (uneven a i) (uneven_law h i) i),
  have e : len tri=3 := by change len (option bool)=3; norm_num [len,fintype.card_option],
  have E := sum_le_sum (λ i (_:i∈univ),g i),
  dsimp only at E,
  rw [←mul_sum,sum_sub_distrib,name_sum,name_sum,e,mul_one] at E,
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (max_right h F) _)
    (div_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ a+2))).trans E
end

end mode

end agnostic
end ds_audit
