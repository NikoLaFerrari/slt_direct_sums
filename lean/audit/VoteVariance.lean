/-
Centered masses and their two extremal coordinates.
-/
import .VoteInputs

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {Z : Type} [fintype Z] [nonempty Z] {w : Z → ℝ} {a b : Z}

lemma sum_square (s : finset Z) (f : Z → ℝ) :
   (∑ i in s,f i)^2 ≤ (s.card:ℝ)*∑ i in s,(f i)^2 :=
begin
  have B : (∑ i in s,∑ j in s,2*f i*f j) ≤
      ∑ i in s, ∑ j in s, ((f i)^2+(f j)^2) :=
    sum_le_sum (λ i _,sum_le_sum (λ j _,by linarith only [sq_nonneg (f i-f j)])),
  simp_rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at B,
  simp_rw [←sum_mul,←mul_sum] at B,
  linarith only [B]
end

lemma var_one (w : Z → ℝ) (a : Z) :
   len Z*deviation w a^2 ≤ (len Z-1)*variance w :=
begin
  have B := sum_square (univ.erase a) (deviation w),
  rw [sum_erase_eq_sub (mem_univ a),sum_erase_eq_sub (mem_univ a),
    card_erase_of_mem (mem_univ a),card_univ,nat.cast_sub (show 1 ≤ fintype.card Z,
      from fintype.card_pos),nat.cast_one,center_sum] at B,
  unfold len variance, linarith only [B]
end

lemma var_two (lo : ∀ i,w b≤w i) (hi : ∀ i,w i≤w a) :
   (deviation w a)^2 + (mean w-w b)^2 ≤ variance w :=
begin
  by_cases e : b=a,
  { subst b,
    have E : mean w=w a := (avg_map _ _ (λ i,le_antisymm (hi i) (lo i))).trans
      (avg_const (flat_law Z) (w a)),
    unfold deviation, rw [E], simpa using var_nonnegative w },
  have g : (deviation w b)^2 ≤ ∑ j in univ.erase a,(deviation w j)^2 :=
    single_le_sum (λ i _,sq_nonneg (deviation w i)) (mem_erase.mpr ⟨e,mem_univ b⟩),
  have F : (mean w-w b)^2=(deviation w b)^2 :=
    by unfold deviation; ring,
  rw [F], unfold variance,
  rw [←add_sum_erase _ (λ i,deviation w i^2) (mem_univ a)],
  exact add_le_add_left g _
end

lemma min_avg (lo : ∀ i,w b≤w i) : 0 ≤ mean w-w b :=
  sub_nonneg.mpr ((avg_const (flat_law Z) (w b)).symm.le.trans (avg_le (flat_law Z) lo))

lemma range_y {t : ℝ} (h : law (marked t w)) (b : Z) :
    len Z*(mean w-w b) ≤ 1-t :=
by rw [mul_sub,mean_total h]; exact sub_le_self _ (mul_nonneg (len_pos _).le (h.1 (some b)))

lemma marked_at_most {t : ℝ} (h : law (marked t w)) : t≤1 :=
begin
  have s : 0 ≤ ∑ i,w i := sum_nonneg (λ i _,h.1 (some i)),
  rw [marked_total h] at s, exact sub_nonneg.mp s
end

lemma income_mono {I : Type} [fintype I] [nonempty I] {t d e : ℝ}
    (h : law (marked t w)) (le : d≤e) :
    income I t d w ≤ income I t e w :=
begin
  apply avg_le (sample_law h),
  intro x, cases drop x, exact le, exact le_refl _
end

end mode

end agnostic
end ds_audit
