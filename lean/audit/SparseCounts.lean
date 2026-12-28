/-
Q2, exact repeat count on disjoint pairs, with other observations allowed.
-/
import .SparseRows

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace sparse

variables {J E I : Type} [fintype J] [fintype E] [fintype I]

variables {q : row J E → ℝ}

def hit {X : Type} (x y : X) : ℝ := if y=x then 1 else 0
def both (j : J) (x : row J E) := hit (a j) x + hit (b j) x

lemma hit_mass {X : Type} [fintype X] (q : X → ℝ) (x : X) :
  avg q (hit x) = q x :=
by simp [avg,hit,mul_ite]

lemma both_mass (j : J) :
  avg q (both j) = q (a j) + q (b j) :=
by rw [show both j = (λ x : row J E, hit (a j) x + hit (b j) x), from rfl,avg_add,hit_mass,hit_mass]

lemma both_sq (j : J) (x : row J E) : (both j x)^2 = both j x :=
begin
  have hn : (a j : row J E) ≠ b j := by simp [a,b],
  unfold both hit, split_ifs with h h' h',
  { exact (hn (h.symm.trans h')).elim },
  all_goals { norm_num }
end

def count {X : Type} (x : X) (z : I → X) : ℕ := (univ.filter (λ i, z i = x)).card

lemma count_hit {X : Type} [fintype X] (x : X) (z : I → X) : (count x z : ℝ) = total (hit x) z :=
begin
  unfold total hit count, rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
end

lemma both_count (j : J) (z : I → row J E) :
  total (both j) z = (count (a j) z : ℝ) + count (b j) z :=
by unfold total both; rw [sum_add_distrib, count_hit,count_hit]; refl

lemma total_rows (u v : J → ℝ) (z : I → row J E) :
  total (pair_fun u v) z =
    ∑ j : J, ((count (a j) z : ℝ)*u j + (count (b j) z : ℝ)*v j) :=
begin
  simp_rw [count_hit,total,sum_mul,← sum_add_distrib], rw [sum_comm],
  refine sum_congr rfl _, intros i hi,
  cases z i with t x,
  { cases t with l r,
    { simp [a,b,hit,ite_mul,pair_fun] },
    { simp [a,b,hit,ite_mul,pair_fun] } },
  { simp [a,b,hit,ite_mul,pair_fun] }
end

def repeats (z : I → row J E) := ∑ j, ((total (both j) z)^2 - total (both j) z)

lemma repeat_moment (hq : law q) :
  avg (samples q) (repeats : (I → row J E) → ℝ) =
    len I*(len I-1)*∑ j, (q (a j) + q (b j))^2 :=
begin
  change avg (samples q) (λ z : I → row J E, ∑ j, ((total (both j) z)^2 - total (both j) z)) = _,
  rw [avg_sum (λ j (z : I → row J E), (total (both j) z)^2 - total (both j) z), mul_sum],
  apply sum_congr rfl, intros j hj,
  rw [avg_sub,total_square hq,total_mean hq],
  simp_rw [both_sq,both_mass], ring
end

lemma repeat_bound {R l : ℝ} (hd : 0 < len J) (hq : law q)
  (hn : 1 ≤ len I) (hl : l*len J = len I) (hR : 0 ≤ R) (h : ∀ j, size q j ≤ R) :
  avg (samples q) (repeats : (I → row J E) → ℝ) ≤ len I*l*R :=
begin
  rw [repeat_moment hq],
  have hp : len J * (∑ j, (q (a j)+q (b j))^2) ≤ R,
  { refine le_trans _ (show R*retained q ≤ R,
         by simpa only [mul_one] using mul_le_mul_of_nonneg_left (retained_le hq) hR),
    unfold retained, rw [mul_sum,mul_sum], apply sum_le_sum, intros j hj,
    rw [pow_two,← mul_assoc,← size_eq], exact mul_le_mul_of_nonneg_right (h j)
      (add_nonneg (hq.1 _) (hq.1 _)) },
  apply le_of_mul_le_mul_left _ hd,
  have hs : 0 ≤ len I := le_trans zero_le_one hn,
  have h1 := mul_le_mul_of_nonneg_left hp (mul_nonneg hs (sub_nonneg.mpr hn)),
  have h2 := mul_le_mul_of_nonneg_right hR hs,
  rw [← hl] at h1 h2 ⊢,
  linarith only [h1,h2]
end
end sparse
end ds_audit
