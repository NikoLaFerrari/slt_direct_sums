/-
Q2. The finite estimate behind the sparse part of Ternary Separation.
Moments of sums on a product law. No limit theorem is used.
-/
import .Columns
import tactic.omega

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace sparse

variables {X I : Type} [fintype X] [fintype I]

def avg (q : X → ℝ) (g : X → ℝ) : ℝ := ∑ x, q x * g x

def samples (q : X → ℝ) (z : I → X) : ℝ := ∏ i, q (z i)
def total (g : X → ℝ) (z : I → X) : ℝ := ∑ i, g (z i)
def len (I : Type) [fintype I] := (fintype.card I : ℝ)

variables {q : X → ℝ}
lemma sample_law (hq : law q) : law (samples q : (I → X) → ℝ) :=
  law.prod (λ i : I, hq)

lemma avg_const (hq : law q) (c : ℝ) : avg q (λ x,c) = c :=
by unfold avg; rw [← sum_mul,hq.2,one_mul]

lemma avg_sum {J : Type} [fintype J] (f : J → X → ℝ) :
  avg q (λ x, ∑ j, f j x) = ∑ j, avg q (f j) :=
by unfold avg; simp_rw [mul_sum]; exact sum_comm

lemma avg_le (hq : law q) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
  avg q f ≤ avg q g :=
sum_le_sum (λ x _, mul_le_mul_of_nonneg_left (h x) (hq.1 x))

lemma avg_scale (q : X → ℝ) (c : ℝ) (f : X → ℝ) :
  avg q (λ x, c*f x) = c * avg q f :=
begin
  unfold avg, rw [mul_sum], exact sum_congr rfl (λ x _,mul_left_comm _ _ _)
end

lemma avg_sub (q : X → ℝ) (f g : X → ℝ) :
  avg q (λ x, f x - g x) = avg q f - avg q g :=
by unfold avg; simp_rw [mul_sub,sum_sub_distrib]

lemma avg_add (q : X → ℝ) (f g : X → ℝ) :
  avg q (λ x, f x + g x) = avg q f + avg q g :=
by unfold avg; simp_rw [mul_add,sum_add_distrib]

def only_one (i : I) (f : X → ℝ) (j : I) (x : X) := if j = i then f x else 1

lemma one_factor (i : I) (f : X → ℝ) (z : I → X) :
  (∏ j, only_one i f j (z j)) = f (z i) :=
begin
  rw [prod_eq_single i],
  { simp [only_one] },
  { intros j _ h, simp [only_one,h] },
  { simp }
end

lemma single_avg (hq : law q) (i : I) (f : X → ℝ) :
  avg (samples q) (λ z : I → X, f (z i)) = avg q f :=
begin
  have E := separate_mul (λ (_ : I),q) (only_one i f),
  simp_rw [one_factor] at E,
  refine E.trans _,
  rw [prod_eq_single i],
  { simp [only_one,avg] },
  { intros j _ h, simp [only_one,h,hq.2] },
  { simp }
end

lemma twice_avg (hq : law q) {i j : I} (hne : i ≠ j) (f : X → ℝ) :
  avg (samples q) (λ z : I → X, f (z i)*f (z j)) = (avg q f)^2 :=
begin
  have E := separate_mul (λ (_ : I),q) (λ k x,only_one i f k x * only_one j f k x),
  simp_rw [prod_mul_distrib,one_factor] at E,
  refine E.trans _,
  rw [← mul_prod_erase _ _ (mem_univ i),prod_eq_single j],
  { simp [only_one,hne,ne.symm hne,avg,pow_two] },
  { intros k hk h,
    have hi := (mem_erase.mp hk).1,
    simp [only_one,h,hi,hq.2] },
  { simp [ne.symm hne] }
end

lemma total_mean (hq : law q) (f : X → ℝ) :
  avg (samples q) (total f : (I → X) → ℝ) = len I * avg q f :=
begin
  have E := @avg_sum (I → X) _ (samples q) I _ (λ i z,f (z i)),
  simp_rw [single_avg hq] at E,
  rw [sum_const,card_univ,nsmul_eq_mul] at E, exact E
end

lemma moment_entry (hq : law q) (i j : I) (f : X → ℝ) :
  avg (samples q) (λ z : I → X, f (z i) * f (z j)) =
  (if j = i then avg q (λ x,(f x)^2) - (avg q f)^2 else 0) + (avg q f)^2 :=
begin
  by_cases h : j=i,
  { subst j, rw [if_pos rfl, sub_add_cancel], simp_rw [← pow_two],
    exact single_avg hq i (λ x, (f x)^2) },
  { rw [if_neg h,zero_add], exact twice_avg hq (ne.symm h) f }
end

lemma total_square (hq : law q) (f : X → ℝ) :
  avg (samples q) (λ z : I → X, (total f z)^2) =
  len I * avg q (λ x, (f x)^2) + len I * (len I-1) * (avg q f)^2 :=
begin
  have h : ∀ z : I → X, (total f z)^2 = ∑ i, ∑ j, f (z i) * f (z j) :=
    λ z, by unfold total; rw [pow_two,sum_mul]; simp_rw [mul_sum],
  simp_rw [h,avg_sum (λ i (z : I → X), ∑ j, f (z i) * f (z j))],
  have inner : ∀ i : I, avg (samples q) (λ z : I → X, ∑ j, f (z i) * f (z j)) =
          avg q (λ x,(f x)^2) - (avg q f)^2 + len I * (avg q f)^2,
  { intro i,
    rw [avg_sum (λ j (z : I → X), f (z i) * f (z j))],
    simp_rw [moment_entry hq],
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul],
    simp [len] },
  simp_rw [inner], rw [sum_const,card_univ,nsmul_eq_mul], unfold len, ring
end

lemma total_sub (f g : X → ℝ) (z : I → X) :
  total (λ x, f x - g x) z = total f z - total g z :=
by unfold total; rw [sum_sub_distrib]

lemma min_minorant (a b : ℝ) :
  1/2*(a+b) - 3/16*(a-b)^2 - 1/3 ≤ min a b :=
begin
  apply le_min,
  { linarith only [sq_nonneg (3*(a-b)+4)] },
  { linarith only [sq_nonneg (3*(a-b)-4)] }
end

lemma adverse_sign (hq : law q) {f g : X → ℝ} (he : avg q f = avg q g)
  (hv : avg q (λ x, (f x-g x)^2) ≤ 1/4) :
  len I * (avg q f - 3/64) - 1/3 ≤
  avg (samples q) (λ z : I → X, min (total f z) (total g z)) :=
begin
  have hn : 0 ≤ len I := nat.cast_nonneg _,
  have hs : law (samples q : (I → X) → ℝ) := sample_law hq,
  have hm := @total_square X I _ _ q hq (λ x, f x - g x),
  rw [avg_sub,he, sub_self, zero_pow (by norm_num : 0 < (2:ℕ)),mul_zero,add_zero] at hm,
  simp_rw [total_sub] at hm,
  refine le_trans _ (avg_le hs (λ z : I → X, min_minorant (total f z) (total g z))),
  rw [avg_sub,avg_const hs,avg_sub,avg_scale,avg_scale,avg_add,total_mean hq,total_mean hq,hm],
  rw [he], linarith only [mul_le_mul_of_nonneg_left hv hn]
end

end sparse
end ds_audit
