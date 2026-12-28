/-
Two simultaneous finite bounds for the sparse case of Q2, for arbitrary retained masses.
-/
import .SparseMean

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace sparse

variables {J E I : Type} [fintype J] [fintype E] [fintype I]

variables {q : row J E → ℝ} {S : (I → row J E) → bool}
  {F : (I → row J E) → row J E → Prop} {R l : ℝ}

def mismatch (S : (I → row J E) → bool) (t : bool) (z : I → row J E) : ℝ :=
  if S z = t then 0 else 1

def error (q : row J E → ℝ) (S : (I → row J E) → bool) (t : bool) :=
  avg (samples q) (mismatch S t)

lemma full_range (hq : law q) (hr : 0 ≤ R) (hR : ∀ j, size q j ≤ R)
  (z : I → row J E) (s : bool) :
  0 ≤ total (value q (λ _, 1) s) z ∧ total (value q (λ _, 1) s) z ≤ len I*R :=
begin
  have hv : ∀ x : row J E, 0 ≤ value q (λ _, 1) s x ∧ value q (λ _, 1) s x ≤ R,
  { intro x, cases x with t e,
    { cases t with j j,
      { change 0 ≤ left_pay q (λ _, 1) s j ∧ left_pay q (λ _, 1) s j ≤ R,
        have H := hR j, unfold size at H,
        cases s; simp [left_pay];
          constructor; linarith only [H,A_nn hq j,B_nn hq j] },
      { change 0 ≤ right_pay q (λ _,1) s j ∧ right_pay q (λ _,1) s j ≤ R,
        have H := hR j, unfold size at H,
        cases s; simp [right_pay];
          constructor; linarith only [H,A_nn hq j,B_nn hq j] } },
    { exact ⟨le_rfl,hr⟩ } },
  refine ⟨sum_nonneg (λ i _,(hv _).1),_⟩,
  have hs : (∑ i : I,R) = len I*R := by rw [sum_const,card_univ,nsmul_eq_mul]; refl,
  rw [← hs], exact sum_le_sum (λ i _,(hv _).2)
end

lemma fixed_sign (hq : law q) (hn : 1 ≤ len I) (hd : 0 < len J)
  (hl : 0 ≤ l) (hlen : l*len J = len I)
  (hs : l*R ≤ 1) (hr : 0 ≤ R) (hR : ∀ j, size q j ≤ R)
  (nest : ∀ z, nested (F z)) (S : (I → row J E) → bool) (t : bool) :
  l*len I * (3/2*retained q - 3/4 - R*error q S t - l*R^2) ≤ len I - score q F S :=
begin
  let G := λ z, total (value q (λ _,1) t) z - (len I*R)*mismatch S t z,
  have hg : ∀ z, G z ≤ total (value q (λ _,1) (S z)) z,
  { intro z, dsimp only [G,mismatch], by_cases ht : S z=t,
    { simp [ht] },
    { rw [if_neg ht,mul_one],
      exact le_trans (sub_nonpos.mpr (full_range hq hr hR z t).2)
        (full_range hq hr hR z (S z)).1 } },
  refine le_trans _ (via_values hq hn hl hlen hs hr hR nest S (show ∀ j : J, (λ _ : J,(1:ℝ)) j ≤ 1, from λ _,le_rfl) hg),
  dsimp only [G,error], rw [avg_sub,avg_scale,total_mean hq],
  have hm : 3/2*retained q-3/4 ≤ avg q (value q (λ _,1) t) := full_mean hd t,
  linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg hl (le_trans zero_le_one hn))]
end

/-- Uniform in the sample size, with a choice of sign after sampling.
    The second conclusion is valid relative to any specified fixed sign. -/
theorem nested_charges (hq : law q) (hn : 1 ≤ len I) (hd : 0 < len J)
  (hl : 0 ≤ l) (hlen : l*len J = len I)
  (hs : l*R ≤ 1) (hr : 0 ≤ R) (hR : ∀ j, size q j ≤ R)
  (nest : ∀ z, nested (F z)) (S : (I → row J E) → bool) :
  l*(len I * (2/3 + 19/960 - 4/3*(1-retained q) - l*R^2) - 1/3) ≤
    len I - score q F S ∧
  ∀ t, l*len I * (3/2*retained q - 3/4 - R*error q S t - l*R^2) ≤ len I - score q F S :=
begin
  refine ⟨_,fixed_sign hq hn hd hl hlen hs hr hR nest S⟩,
  linarith only [lower_both hq hn hd hl hlen hs hr hR nest S]
end
end sparse
end ds_audit
