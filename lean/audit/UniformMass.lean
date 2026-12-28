/-
Q2, sharp first-sample bound. The only analytic input to the allocation
argument is the following inequality for finite collections of real
masses. No restriction on the dependence between coordinates is made.
-/
import .Rounding

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace uniform

variables {J : Type} [fintype J]

def cap (m : ℕ) : ℝ := if m = 2 then 4/7 else 1 - 1/(m:ℝ)

lemma mass_quad {w p : J → ℝ} (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, w i ≤ p i)
  (s : finset J) (c : ℝ) :
  2*c*(∑ i in s,w i) - (s.card:ℝ)*c^2 ≤ ∑ i in s, w i * p i :=
begin
  have he : (∑ i in s,c^2) = s.card*c^2 := by rw [sum_const,nsmul_eq_mul],
  rw [← he,mul_sum,←sum_sub_distrib],
  refine sum_le_sum (λ i _,_),
  linarith only [sq_nonneg (w i - c), mul_le_mul_of_nonneg_left (hp i) (hw i)]
end

lemma except_one {w p : J → ℝ} {x : ℝ} (j : J) (hx : x = 1 - ∑ i,w i)
  (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, w i ≤ p i) (c : ℝ) :
  2*c*(1-x-w j) - ((fintype.card J:ℝ)-1)*c^2 + w j*p j ≤ ∑ i,w i*p i :=
begin
  have hs : (∑ i in univ.erase j,w i) = 1-x-w j,
  { linarith only [sum_erase_add _ w (mem_univ j),hx] },
  have n : (↑(univ.erase j).card:ℝ) = fintype.card J-1,
  { rw [card_erase_of_mem (mem_univ j),card_univ,nat.cast_sub],
    { rw [nat.cast_one] },
    { exact fintype.card_pos_iff.mpr ⟨j⟩ } },
  have he := mass_quad hw hp (univ.erase j) c,
  rw [hs,n] at he,
  exact (add_le_add_right he (w j*p j)).trans_eq (sum_erase_add _ (λ i,w i*p i) (mem_univ j))
end

lemma large_bound {w p : J → ℝ} {x : ℝ} (j : J) (hx : x = 1 - ∑ i,w i)
  (hx₀ : 0 ≤ x) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, w i ≤ p i) (hj : p j ≤ 1/2)
  (hn : 4 ≤ fintype.card J) :
  1/(fintype.card J:ℝ) ≤ (∑ i,w i*p i) + x*(1-p j) :=
begin
  let c : ℝ := 1/(fintype.card J:ℝ),
  have hn' : 4 ≤ (fintype.card J:ℝ) := by exact_mod_cast hn,
  have hs : 0 < (fintype.card J:ℝ) := by linarith,
  have hc : c ≤ 1/4 := (div_le_div_of_le_left zero_le_one (by norm_num) hn'),
  have he : (fintype.card J:ℝ)*c = 1 := mul_div_cancel' _ hs.ne',
  have hv := mass_quad hw hp univ c,
  rw [card_univ, pow_two,← mul_assoc, he,one_mul] at hv,
  change c ≤ _,
  have hx' : 2*c*x = 2*c*(1-∑ i,w i) := by rw [hx],
  dsimp only at hv,
  linarith only [hv, hx',
    mul_le_mul_of_nonneg_left (show 2*c ≤ 1-p j, by linarith) hx₀]
end

/-- The probability p j is a largest oriented column probability. The
    inequality itself needs only p j <= 1/2 at this stage. -/
theorem allocation_bound {w p : J → ℝ} {x : ℝ} (j : J)
  (hx : x = 1 - ∑ i,w i) (hx₀ : 0 ≤ x)
  (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, w i ≤ p i) (hj : p j ≤ 1/2)
  (hn : 2 ≤ fintype.card J) :
  1 - cap (fintype.card J) ≤ (∑ i,w i*p i) + x*(1-p j) :=
begin
  by_cases h4 : 4 ≤ fintype.card J,
  { have hne : fintype.card J ≠ 2 := by linarith,
    rw [cap,if_neg hne,sub_sub_cancel],
    exact large_bound j hx hx₀ hw hp hj h4 },
  have small : fintype.card J = 2 ∨ fintype.card J = 3 := begin
    by_cases h : fintype.card J = 2,
    { exact or.inl h },
    { right, have h3 := lt_of_le_of_ne hn (ne.symm h), linarith }
  end,
  by_cases hy : w j ≤ x,
  { have he := except_one j hx hw hp (1/4),
    have hy' := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hy),
    cases small with h h; norm_num [h,cap] at he ⊢; linarith only [he,hy'] },
  { have hy' := mul_le_mul_of_nonneg_left (hp j) (sub_nonneg.mpr (le_of_not_ge hy)),
    cases small with h h,
    { have he := except_one j hx hw hp (1-x-w j),
      norm_num [h,cap] at he ⊢,
      linarith only [he,hy',sq_nonneg (2*x + w j - 1),sq_nonneg (7*w j - 3)] },
    { have he := except_one j hx hw hp ((1-x-w j)/2),
      norm_num [h,cap] at he ⊢,
      linarith only [he,hy',sq_nonneg x,sq_nonneg (3*w j - 1)] } }
end

end uniform
end ds_audit
