/-
Replace draws independently by an arbitrary fixed record. Conditional
on the old sample this scales every centered comparison by exactly 1-q.
-/
import .TransferTrace

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

open function
variables {I Z H : Type} [fintype Z] [fintype I] [fintype H] [nonempty H]
variables {T : H → Z → ℝ} {p r : Z → ℝ} {x : Z} {h b a : ℝ} {z : I → Z} {s : bool}

def spike (x y : Z) : ℝ := if y=x then 1 else 0
def mixture (p : Z → ℝ) (x : Z) (q : ℝ) (y : Z) := (1-q)*p y + q * spike x y
def kernel (x : Z) (q : ℝ) (y : Z) := mixture (spike y) x q

lemma spike_test (x : Z) (f : Z → ℝ) : avg (spike x) f = f x :=
by simp [avg,spike]

lemma spike_law (x : Z) : law (spike x) :=
begin
  split,
  { intro y,unfold spike;split_ifs;norm_num },
  { simpa [avg] using spike_test x (λ _,(1:ℝ)) }
end

lemma mixture_test (p : Z → ℝ) (x : Z) (q : ℝ) (f : Z → ℝ) :
   avg (mixture p x q) f = (1-q)*avg p f+q*f x :=
begin
  rw [←spike_test x f],
  unfold avg mixture,simp_rw [add_mul,sum_add_distrib,mul_sum,mul_assoc]
end

lemma mixture_law (hp : law p) (x : Z) {q : ℝ} (pos : 0 ≤ q) (hi : q ≤ 1) :
   law (mixture p x q) :=
begin
  refine ⟨λ y,add_nonneg (mul_nonneg (sub_nonneg.mpr hi) (hp.1 _))
    (mul_nonneg pos ((spike_law x).1 _)),_⟩,
  have g := mixture_test p x q (λ _,1),
  rw [avg_const hp,mul_one,mul_one,sub_add_cancel] at g,
  simpa [avg] using g
end

lemma kernel_test (hp : law p) (x : Z) (q : ℝ) (y : Z) :
   avg p (λ t,kernel x q t y) = mixture p x q y :=
begin
  have E : avg p (λ t,spike t y) = p y := by simp [avg,spike],
  unfold kernel mixture,rw [avg_add,avg_scale,avg_const hp,E]
end

lemma apply_kernel (hp : law p) (x : Z) (q : ℝ) (F : (I → Z) → ℝ) :
   avg (samples p) (λ z : I → Z,avg (product (λ i,kernel x q (z i))) F) =
   avg (samples (mixture p x q)) F :=
begin
  have E : ∀ v : I → Z,
    (∑ z : I → Z,samples p z * product (λ i,kernel x q (z i)) v)=samples (mixture p x q) v,
  { intro v,unfold samples product,rw [separate_mul (λ i : I,p) (λ i y,kernel x q y (v i))],
    exact prod_congr rfl (λ i _,kernel_test hp x q (v i)) },
  unfold avg,simp_rw [mul_sum],rw [sum_comm],
  refine sum_congr rfl _,intros v _,rw [←E v,sum_mul],
  exact sum_congr rfl (λ z _,(mul_assoc _ _ _).symm)
end

lemma product_total_mean {P : I → Z → ℝ} (hp : ∀ i,law (P i)) (f : Z → ℝ) :
    avg (product P) (sparse.total f) = ∑ i,avg (P i) f :=
begin
  have A : avg (product P) (sparse.total f) = ∑ i, avg (product P) (λ z,f (z i)) :=
    avg_sum (λ i (z : I → Z),f (z i)),
  rw [A],
  refine sum_congr rfl _,intros i _,
  have E := replace P (P i) i (hp i) (λ z,f (z i)),
  simp_rw [update_same,avg_const (product_law hp),update_eq_self] at E,
  exact E.symm
end

variables {q : ℝ}

lemma diluted (T : H → Z → ℝ) (p : Z → ℝ) (x : Z)
   (pos : 0 ≤ q) (hi : q ≤ 1) (z : I → Z) (j : H) :
   avg (product (λ i,kernel x q (z i))) (λ w,centered T (mixture p x q) w j)
      = (1-q)*centered T p z j :=
begin
  have P : ∀ i,law (kernel x q (z i)) :=
    λ i,mixture_law (spike_law _) x pos hi,
  unfold centered,rw [avg_sub,avg_const (product_law P),product_total_mean P],
  unfold kernel,simp_rw [mixture_test,spike_test],
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul],
  unfold sparse.total len,ring
end

lemma fixed_report (T : H → Z → ℝ) (p : Z → ℝ) (x : Z)
   (pos : 0 ≤ q) (hi : q ≤ 1) (z : I → Z) :
   (1-q)*score T p z ≤
    avg (product (λ i,kernel x q (z i))) (score T (mixture p x q)) :=
begin
  have P : ∀ i,law (kernel x q (z i)) :=
    λ i,mixture_law (spike_law _) x pos hi,
  obtain ⟨s,j,w⟩ := choose_sign T p z,
  rw [w,mul_left_comm,←diluted T p x pos hi z j,←avg_scale],
  exact avg_le (product_law P) (λ w,dominates _ _ _ _ _)
end

theorem thinning (hp : law p) (T : H → Z → ℝ) (x : Z)
    (pos : 0 ≤ q) (hi : q ≤ 1) (I : Type) [fintype I] :
    (1-q)*experiment I T p ≤ experiment I T (mixture p x q) :=
begin
  unfold experiment,rw [←avg_scale,←apply_kernel hp],
  exact avg_le (sample_law hp) (fixed_report T p x pos hi)
end

end transfer
end ds_audit
