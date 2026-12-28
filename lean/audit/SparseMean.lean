/-
Q2, take expectations and allow a sign and prediction chosen after sampling.
-/
import .SparseCharge

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace sparse

variables {J E I : Type} [fintype J] [fintype E] [fintype I]

variables {q : row J E → ℝ} {S : (I → row J E) → bool}
  {F : (I → row J E) → row J E → Prop} {R l : ℝ}

def payoff (q : row J E → ℝ) (P : row J E → Prop) (s : bool) (z : I → row J E) :=
  let v : ℝ := ∑ x, if P x then (count x z:ℝ)-len I*q x else 0
  in if s then v else -v

lemma count_total {X : Type} [fintype X] (z : I → X) :
  (∑ x : X,(count x z:ℝ)) = len I :=
begin
  simp_rw [count_hit,total], rw [sum_comm],
  have hc : ∀ i : I, ∑ x, hit x (z i) = 1,
  { intro i, rw [sum_eq_single (z i)],
    { simp [hit] }, { intros x _ h, simp [hit,ne.symm h] }, { simp } },
  simp_rw [hc], simp [len, card_univ]
end

lemma cost_eq (hq : law q) (P : row J E → Prop) (s : bool) (z : I → row J E) :
  cost q P s z = len I - payoff q P s z :=
begin
  unfold cost payoff, dsimp, cases s,
  { suffices h : (∑ x, fee ff (P x) (len I*q x) (count x z)) =
       (∑ x, len I*q x) +
         (∑ x, if P x then (count x z:ℝ)-len I*q x else 0),
    { rw [← mul_sum,hq.2,mul_one] at h, rw [if_neg (by simp : ff ≠ tt),sub_neg_eq_add], exact h },
    rw [← sum_add_distrib], exact sum_congr rfl
      (λ x _,by by_cases hp : P x; simp [fee,side,hp]) },
  { rw [if_pos rfl,← count_total z,← sum_sub_distrib],
    apply sum_congr rfl, intros x _,
    by_cases h : P x; simp [fee,side,h,count_total] }
end
def score (q : row J E → ℝ) (F : (I → row J E) → row J E → Prop)
  (S : (I → row J E) → bool) :=
    avg (samples q) (λ z, payoff q (F z) (S z) z)

lemma mean_cost (hq : law q) :
  avg (samples q) (λ z, cost q (F z) (S z) z) = len I - score q F S :=
begin
  simp_rw [cost_eq hq], rw [avg_sub,avg_const (sample_law hq)], refl
end

lemma via_values (hq : law q) (hn : 1 ≤ len I) (hl : 0 ≤ l) (hlen : l*len J = len I)
  (hs : l*R ≤ 1) (hr : 0 ≤ R) (hR : ∀ j, size q j ≤ R)
  (nest : ∀ z, nested (F z)) (S : (I → row J E) → bool)
  {w : J → ℝ} (hw : ∀ j, w j ≤ 1) {G : (I → row J E) → ℝ}
  (hg : ∀ z, G z ≤ total (value q w (S z)) z) :
  l*(avg (samples q) G - len I*l*R^2) ≤ len I - score q F S :=
begin
  have hc : law (samples q : (I → row J E) → ℝ) := sample_law hq,
  have h : ∀ z, l*(G z - R*repeats z) ≤ cost q (F z) (S z) z :=
    λ z, le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (hg z) _) hl)
      (pointwise hq hl hlen hs hR hw z (nest z) (S z)),
  have he := avg_le hc h,
  rw [avg_scale,avg_sub,avg_scale,mean_cost hq] at he,
  have he' := repeat_bound (show 0 < len J, by
    { by_contra ht, have ht' := mul_nonpos_of_nonneg_of_nonpos hl (le_of_not_gt ht),
      linarith only [hn,hlen,ht'] }) hq hn hlen hr hR,
  linarith only [he,mul_le_mul_of_nonneg_left he' (mul_nonneg hl hr)]
end

lemma lower_both (hq : law q) (hn : 1 ≤ len I) (hd : 0 < len J)
  (hl : 0 ≤ l) (hlen : l*len J = len I)
  (hs : l*R ≤ 1) (hr : 0 ≤ R) (hR : ∀ j, size q j ≤ R)
  (nest : ∀ z, nested (F z)) (S : (I → row J E) → bool) :
  l*(len I * (4/3*retained q - 3/5 - 3/64 - l*R^2) - 1/3) ≤
    len I - score q F S :=
begin
  let f := value q (clipped q) tt, let g := value q (clipped q) ff,
  let G := λ z : I → row J E, min (total f z) (total g z),
  have he : avg q f = avg q g := same_mean hd _ _ _,
  have h : len I * (avg q f - 3/64) - 1/3 ≤ avg (samples q) G :=
    adverse_sign hq he (clipped_var hd hq),
  have hg : ∀ z, G z ≤ total (value q (clipped q) (S z)) z,
  { intro z, cases S z, exact min_le_right _ _, exact min_le_left _ _ },
  have hw : ∀ j, clipped q j ≤ 1 := λ j,wt_le (size q j),
  refine le_trans _ (via_values hq hn hl hlen hs hr hR nest S hw hg),
  refine mul_le_mul_of_nonneg_left _ hl,
  have hv : 4/3*retained q-3/5 ≤ avg q f := clipped_mean hd tt,
  linarith only [h, mul_le_mul_of_nonneg_left hv (le_trans zero_le_one hn)]
end

end sparse
end ds_audit
