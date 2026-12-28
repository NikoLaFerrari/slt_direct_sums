/-
Q2, exact maximum at one observation, including the two-column exception.
The sharpness examples are correctness rows: unit vectors on all names,
or the two unit vectors with an additional blank row.
-/
import .UniformRows
import data.fintype.option

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace uniform

variables {Z J : Type} [fintype Z] [fintype J] [nonempty J]

def first_value (q : Z → ℝ) (F : Z → J → Prop) : ℝ :=
  ∑ z, q z * univ.sup' univ_nonempty (deviation q F z)

lemma upper {q : Z → ℝ} (hq : law q) (F : Z → J → Prop)
  (hn : 2 ≤ fintype.card J) : first_value q F ≤ cap (fintype.card J) :=
begin
  choose s hs hs' using (λ z : Z,exists_mem_eq_sup' univ_nonempty (deviation q F z)),
  unfold first_value, simp_rw [hs'],
  exact selector_bound hq F s hn
end

lemma via_selector {q : Z → ℝ} (hq : law q) (F : Z → J → Prop) (s : Z → J) :
  chosen q F s ≤ first_value q F :=
sum_le_sum (λ z _, mul_le_mul_of_nonneg_left (le_sup' _ (mem_univ (s z))) (hq.1 _))

def flat (j : J) : ℝ := 1/(fintype.card J:ℝ)

lemma law_flat : law (flat : J → ℝ) :=
begin
  have hn : (fintype.card J:ℝ) ≠ 0 := (nat.cast_pos.mpr fintype.card_pos).ne',
  refine ⟨λ j, div_nonneg zero_le_one (nat.cast_nonneg _),_⟩,
  unfold flat, rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel' _ hn]
end

lemma many_names (J : Type) [fintype J] [nonempty J] (hn : 3 ≤ fintype.card J) :
  first_value (flat : J → ℝ) (λ i j : J,i = j) = cap (fintype.card J) :=
begin
  have hq : law (flat : J → ℝ) := law_flat,
  apply le_antisymm (upper hq (λ i j : J,i = j) (by linarith)),
  refine le_trans _ (via_selector hq (λ i j : J,i = j) id),
  have hne : fintype.card J ≠ 2 := by linarith,
  rw [cap,if_neg hne],
  have hh : ∀ i : J, deviation flat (λ a b : J,a=b) i (id i) = 1 - 1/(fintype.card J:ℝ),
  { intro i, have hp := hq.le_one i,
    change (1:ℝ)/(fintype.card J:ℝ) ≤ 1 at hp,
    simp [deviation,mass,flat,abs_of_nonneg (sub_nonneg.mpr hp)], simpa using hp },
  unfold chosen, simp_rw [hh],
  rw [← sum_mul,hq.2,one_mul]
end

def two_prob : option bool → ℝ
| none := 2/7
| (some ff) := 2/7
| (some tt) := 3/7

def two_rows (z : option bool) (j : bool) := z = some j

lemma two_names : law two_prob ∧ first_value two_prob two_rows = 4/7 :=
begin
  have hq : law two_prob,
  { split,
    { rintro (_|(_|_)); norm_num [two_prob] },
    { rw [fintype.sum_option,fintype.sum_bool], norm_num [two_prob] } },
  refine ⟨hq, le_antisymm _ _⟩,
  { have h := upper hq two_rows (by simp),
    norm_num [cap] at h, exact h },
  { refine le_trans _ (via_selector hq _ (λ z, z.get_or_else tt)),
    unfold chosen, rw [fintype.sum_option,fintype.sum_bool],
    norm_num [deviation,mass,two_rows,two_prob,fintype.sum_option,
      fintype.sum_bool,option.get_or_else,abs_of_neg,abs_of_pos] }
end

/-- All finite row laws on m columns have expected first-draw supremum
    at most cap m, and both formulas for cap are attained. -/
theorem one_draw (q : Z → ℝ) (F : Z → J → Prop) :
  (law q → 2 ≤ fintype.card J → first_value q F ≤ cap (fintype.card J)) ∧
  (3 ≤ fintype.card J → law (flat : J → ℝ) ∧
     first_value (flat : J → ℝ) (λ i j : J,i=j) = cap (fintype.card J)) ∧
  (law two_prob ∧ first_value two_prob two_rows = 4/7) :=
  ⟨λ hq hn,upper hq F hn, λ hn,⟨law_flat,many_names J hn⟩, two_names⟩

end uniform
end ds_audit
