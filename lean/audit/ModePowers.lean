/-
Q3. Finite geometric mean bounds. Pair the four indices of a double sum
with their reflections, so all arithmetic stays in the ordered field.
-/
import .ModeSquare
import algebra.big_operators.intervals

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

variables {n : ℕ} {t : ℝ}

def series (n : ℕ) (t : ℝ) : ℝ := ∑ i in range n, t^i
def factor (n : ℕ) (t : ℝ) : ℝ := t*series n t / n

lemma recurrence (n : ℕ) (t : ℝ) :
    series (n+1) t = series n t + t^n :=
sum_range_succ _ _

lemma series_mul (n : ℕ) (t : ℝ) : series n t*(1-t)=1-t^n :=
begin
  induction n with n ih,
  { simp [series] },
  rw [recurrence, pow_succ],
  linarith only [ih]
end

lemma series_ge (n : ℕ) (ht : 0 ≤ t) (ht' : t ≤ 1) : (n:ℝ)*t^n ≤ t*series n t :=
begin
  have h : ∑ i in range n,t^n ≤ ∑ i in range n,t*t^i,
  { refine sum_le_sum _,
    intros i hi, rw [←pow_succ],
    exact pow_le_pow_of_le_one ht ht' (mem_range.mp hi) },
  rw [←mul_sum,sum_const,card_range,nsmul_eq_mul] at h, exact h
end

lemma pairwise {x y z : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x*y=z^2) : 2*z ≤ x+y :=
begin
  by_contra v,
  have hs := lt_of_not_ge v,
  have hp := mul_pos (sub_pos.mpr hs) (add_pos_of_pos_of_nonneg
      ((add_nonneg hx hy).trans_lt hs) (add_nonneg hx hy)),
  linarith only [hp,h,sq_nonneg (x-y)]
end

lemma series_square (n : ℕ) (ht : 0 ≤ t) :
    (n:ℝ)^2*(t*t^n) ≤ (t*series n t)^2 :=
begin
  let a := λ i:ℕ, t*t^i,
  have h : ∀ i ∈ range n, a i*a (n-1-i)=t*t^n,
  { intros i hi,
    have E : 1+i+(n-1-i)=n := by have := mem_range.mp hi; omega,
    dsimp [a], calc
      t*t^i*(t*t^(n-1-i)) = t*(t^1*t^i*t^(n-1-i)) : by rw [pow_one]; ring
      ... = t*t^n : by rw [←pow_add,←pow_add,E] },
  have g : ∑ i in range n, ∑ j in range n, 2*(t*t^n) ≤
       ∑ i in range n, ∑ j in range n, (a i*a j+a (n-1-i)*a (n-1-j)),
  { refine sum_le_sum (λ i hi, sum_le_sum (λ j hj, _)),
    have hp : ∀ i, 0 ≤ a i := λ i,mul_nonneg ht (pow_nonneg ht i),
    apply pairwise (mul_nonneg ht (pow_nonneg ht n))
      (mul_nonneg (hp _) (hp _)) (mul_nonneg (hp _) (hp _)),
    rw [mul_mul_mul_comm,h i hi,h j hj,sq] },
  have fr := sum_range_reflect a n,
  have prod2 : ∀ b : ℕ → ℝ,(∑ i in range n, ∑ j in range n,b i*b j) =
       (∑ i in range n,b i)*(∑ j in range n,b j) := by
    intro b; simp_rw [sum_mul,mul_sum],
  simp only [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at g,
  rw [prod2 a,prod2 (λ j,a (n-1-j)),fr] at g,
  have ia : ∑ i in range n,a i = t*series n t := mul_sum.symm,
  rw [ia] at g,
  linarith only [g]
end

lemma series_pos (hn : 0 < n) (ht : 0 < t) : 0 < series n t :=
begin
  unfold series,
  exact sum_pos (λ i _,pow_pos ht i) ⟨0,mem_range.mpr hn⟩
end

lemma geo_data (hn : 0 < n) (ht : 0 < t) (ht' : t ≤ 1) :
    0 < factor n t ∧ t ≤ factor n t*(n*(1-t)+t) ∧ t*t^n ≤ (factor n t)^2 :=
begin
  have hp : (0:ℝ) < n := nat.cast_pos.mpr hn,
  unfold factor,
  refine ⟨div_pos (mul_pos ht (series_pos hn ht)) hp,_,_⟩,
  { rw [div_mul_eq_mul_div, le_div_iff hp],
    have g : (n:ℝ) ≤ series n t*(n*(1-t)+t),
    { have u := congr_arg (λ a : ℝ,(n:ℝ)*a) (series_mul n t),
      dsimp only at u, linarith only [u, series_ge n ht.le ht'] },
    linarith only [mul_le_mul_of_nonneg_left g ht.le] },
  { rw [div_pow,le_div_iff (pow_pos hp _)],
    rw [mul_comm], exact series_square n ht.le }
end

end mode

end agnostic
end ds_audit
