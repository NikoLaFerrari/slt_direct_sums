/-
First and second moments of two nested hit counts in an ordered sample.
The smaller count will track one type of common external observation.
-/
import .TransferWindow

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

variables {I Z : Type} [fintype Z] [fintype I] {p : Z → ℝ}

def flag (A : Z → Prop) (x : Z) : ℝ := if A x then 1 else 0
def count (A : Z → Prop) (z : I → Z) := total (flag A) z

lemma flag_bounds (A : Z → Prop) (x : Z) : 0 ≤ flag A x ∧ flag A x ≤ 1 :=
by unfold flag;split_ifs;norm_num

lemma count_bounds (A : Z → Prop) (z : I → Z) : 0 ≤ count A z ∧ count A z ≤ len I :=
begin
  refine ⟨sum_nonneg (λ i _,(flag_bounds A (z i)).1),_⟩,
  have top : (∑ i : I,(1:ℝ))=len I := by rw [sum_const,card_univ,nsmul_eq_mul,mul_one];refl,
  exact (sum_le_sum (λ i _,(flag_bounds A (z i)).2)).trans_eq top
end

lemma freq (hp : law p) (A : Z → Prop) : 0 ≤ avg p (flag A) ∧ avg p (flag A) ≤ 1 :=
⟨(avg_const hp 0).symm.trans_le (avg_le hp (λ z,(flag_bounds A z).1)),
 (avg_le hp (λ z,(flag_bounds A z).2)).trans_eq (avg_const hp 1)⟩

lemma product_total (hp : law p) (f g : Z → ℝ) :
   avg (samples p) (λ z : I → Z,total f z * total g z) =
    len I * avg p (λ x,f x*g x) + len I * (len I - 1) * (avg p f * avg p g) :=
begin
  have E := @total_square Z I _ _ p hp (λ x,f x-g x),
  have F := @total_square Z I _ _ p hp f,
  have G := @total_square Z I _ _ p hp g,
  have sq : ∀ a b : ℝ,(a-b)^2=a^2+b^2-2*(a*b) := λ a b,by ring,
  rw [avg_sub p f g] at E,
  simp_rw [total_sub,sq,avg_sub,avg_add,avg_scale] at E,
  linarith only [E,F,G]
end

lemma cross_total (hp : law p) {A B : Z → Prop} (nest : ∀ z,B z → A z) :
   avg (samples p) (λ z : I → Z,count B z*(len I-count A z)) =
    len I * avg p (flag B) * (len I-1) * (1-avg p (flag A)) :=
begin
  have E := @product_total I Z _ _ p hp (flag B) (flag A),
  have g : ∀ z,flag B z * flag A z = flag B z,
  { intro z,by_cases b : B z,
    { simp [flag,b,nest z b] },
    { simp [flag,b] } },
  simp_rw [g] at E,
  unfold count,simp_rw [mul_sub,mul_comm (sparse.total (flag B) _) (len I)],
  rw [avg_sub,avg_scale,total_mean hp,E], ring
end

lemma count_moment (hp : law p) (B : Z → Prop) :
    avg (samples p) (λ z : I → Z,(count B z)^2) ≤ len I*avg p (flag B)+(len I*avg p (flag B))^2 :=
begin
  have g : ∀ z,(flag B z)^2 = flag B z := by intro z;unfold flag;split_ifs;norm_num,
  unfold count,rw [total_square hp],simp_rw [g],
  have h : 0 ≤ len I := nat.cast_nonneg _,
  linarith only [mul_nonneg h (sq_nonneg (avg p (flag B)))]
end

end transfer
end ds_audit
