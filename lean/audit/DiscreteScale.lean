/-
The finite guarantee is homogeneous in the masses. Restricting the law to
a box therefore preserves the comparison after scaling by the mass of that box.
-/
import .DiscreteRisk

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve

local attribute [-instance] fin.decidable_eq decidable_eq_of_subsingleton

variables {X Y H I : Type} {n : ℕ} {p : I → ℝ} {T : H → X → Y}
variables {F : rule X Y n} {L : ℝ}

lemma scaled {d : ℕ} (p : I → ℝ) (c : ℝ) (x : fin d → I) :
   weight (λ i,c*p i) x = c^d*weight p x :=
by unfold weight; rw [prod_mul_distrib,fin.prod_const]

lemma scale_finite [fintype I] (h : bound T F L) (hp : ∀ i,0 ≤ p i)
    (z : I → X × Y) (a : H) :
   ∑ x : fin (n+1) → I, weight p x * diff z F (T a) x ≤ L * (∑ i,p i)^(n+1) :=
begin
  let c := ∑ i,p i,
  have ge : 0 ≤ c := sum_nonneg (λ i _,hp i),
  rcases ge.eq_or_lt with e|pos,
  { have E : p = λ _,0 :=
      funext (λ i,le_antisymm ((single_le_sum (λ j _,hp j) (mem_univ i)).trans_eq e.symm) (hp i)),
    simp [E,weight,fin.prod_const] },
  let q := λ i,p i/c,
  have law_q : law q :=
    ⟨λ i,div_nonneg (hp i) pos.le,by dsimp only [q]; rw [←sum_div]; exact div_self pos.ne'⟩,
  have G := h _ _ q z law_q a,
  rw [←finite_average law_q] at G,
  have W : ∀ x : fin (n+1) → I, weight p x=c^(n+1)*weight q x,
  { intro x, rw [←scaled],
    have E : (λ i,c*q i)=p := funext (λ i,mul_div_cancel' _ pos.ne'),
    rw [E] },
  simp_rw [W,mul_assoc,←mul_sum],
  exact (mul_le_mul_of_nonneg_left G (pow_nonneg pos.le _)).trans_eq (mul_comm _ _)
end

lemma bounded_box (h : bound T F L) (hp : discrete p)
    (z : I → X × Y) (a : H) (s : finset I) :
   (∑ x in box (n+1) s,weight p x * diff z F (T a) x) ≤
     L * ∑ x in box (n+1) s,weight p x :=
begin
  rw [weight_box,sum_box],
  have E := @scale_finite X Y H ↥s n (λ i,p (i : I)) T F L _ h
      (λ i,hp.1 (i : I)) (λ i,z (i : I)) a,
  have J : (∑ i : ↥s,p (i : I)) = ∑ i in s,p i := sum_finset_coe p s,
  rw [J] at E, exact E
end

end curve

end agnostic
end ds_audit
