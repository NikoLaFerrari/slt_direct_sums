/-
Q2, sparse case. Each of d slots has two nested observation types.
Every other outcome is retained as a distinct member of E.
-/
import .SampleMoments

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace sparse

variables {J E I : Type} [fintype J] [fintype E] [fintype I]

abbreviation row (J E : Type) := (J ⊕ J) ⊕ E
def a (j : J) : row J E := sum.inl (sum.inl j)
def b (j : J) : row J E := sum.inl (sum.inr j)
def ext (x : E) : row J E := sum.inr x
def pair_fun (u v : J → ℝ) : row J E → ℝ :=
  sum.elim (sum.elim u v) (λ _,0)

lemma sum_row (f : row J E → ℝ) :
  ∑ x, f x = (∑ j, (f (a j)+f (b j))) + ∑ x, f (ext x) :=
by rw [fintype.sum_sum_type,fintype.sum_sum_type,sum_add_distrib]; refl

variables {q : row J E → ℝ}

def retained (q : row J E → ℝ) := ∑ j : J, (q (a j)+q (b j))

lemma retained_le (hq : law q) : retained q ≤ 1 :=
begin
  have h := hq.2, rw [sum_row] at h,
  unfold retained,
  have hg : 0 ≤ ∑ x, q (ext x) := sum_nonneg (λ x _, hq.1 _),
  linarith only [hg,h]
end

def A (q : row J E → ℝ) (j : J) := len J*q (a j)
def B (q : row J E → ℝ) (j : J) := len J*q (b j)
def size (q : row J E → ℝ) (j : J) := A q j+B q j

lemma size_eq (q : row J E → ℝ) (j : J) :
  size q j = len J * (q (a j)+q (b j)) :=
by rw [mul_add]; refl

lemma A_nn (hq : law q) (j : J) : 0 ≤ A q j :=
  mul_nonneg (nat.cast_nonneg _) (hq.1 _)
lemma B_nn (hq : law q) (j : J) : 0 ≤ B q j :=
  mul_nonneg (nat.cast_nonneg _) (hq.1 _)
lemma size_nn (hq : law q) (j : J) : 0 ≤ size q j :=
  add_nonneg (A_nn hq j) (B_nn hq j)

def cap_wt (s : ℝ) := 1 / max 1 s

lemma wt_pos (s : ℝ) : 0 < cap_wt s :=
  div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
lemma wt_le (s : ℝ) : cap_wt s ≤ 1 :=
  (div_le_iff (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) s))).mpr
  (by rw [one_mul]; exact le_max_left _ _)

lemma cap_lower (x y : ℝ) :
  4/3*(x+y)-3/5 ≤ x^2+y^2+cap_wt (x+y)*x*y :=
begin
  by_cases h : x+y ≤ 1,
  { unfold cap_wt, rw [max_eq_left h, div_one],
    linarith only [sq_nonneg (x-y),sq_nonneg (9*(x+y)-8)] },
  { have hs := le_of_not_ge h,
    have hw := wt_le (x+y),
    have hh : cap_wt (x+y)*(x+y)^2 = x+y,
    { unfold cap_wt, rw [max_eq_right hs,pow_two,← mul_assoc,one_div,
                            inv_mul_cancel (by linarith : x+y ≠ 0),one_mul] },
    linarith only [hh, mul_nonneg (sub_nonneg.mpr (le_trans hw (by norm_num : (1:ℝ) ≤ 2)))
      (sq_nonneg (x-y)),sq_nonneg (12*(x+y)-13)] }
end

lemma cap_variance {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
  (cap_wt (x+y))^2*x*y*(x+y) ≤ (x+y)/4 :=
begin
  have hc : cap_wt (x+y)*(x+y) ≤ 1,
  { unfold cap_wt, rw [div_mul_eq_mul_div,one_mul],
    exact (div_le_iff (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) (x+y)))).mpr
      (by rw [one_mul]; exact le_max_right _ _) },
  have hs := add_nonneg hx hy,
  have hs' := mul_nonneg (wt_pos (x+y)).le hs,
  have hm := mul_nonneg (sub_nonneg.mpr hc) (add_nonneg zero_le_one hs'),
  refine le_trans (mul_le_mul_of_nonneg_right (show (cap_wt (x+y))^2*x*y ≤ 1/4, from _) hs) (le_of_eq _),
  { linarith only [hm,mul_nonneg (sq_nonneg (cap_wt (x+y))) (sq_nonneg (x-y))] },
  { ring }
end
end sparse
end ds_audit
