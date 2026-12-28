/-
Reintegrating one draw in a sample. The coordinates here are independent
but need not have the same laws.
-/
import .SampleMoments
import data.fintype.prod

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

open function
variables {I Z : Type} [fintype Z] [fintype I]

def product (p : I → Z → ℝ) (z : I → Z) := ∏ i,p i (z i)
lemma product_law {p : I → Z → ℝ} (h : ∀ i,law (p i)) : law (product p) := law.prod h

def swap (i : I) (v : (I → Z) × Z) : (I → Z) × Z :=
  (@update I (λ _,Z) _ v.1 i v.2,v.1 i)

lemma undo (i : I) : involutive (swap i : ((I → Z) × Z) → (I → Z) × Z) :=
by rintro ⟨z,a⟩; simp [swap,update_eq_self,update_idem]

lemma mass_update (p : I → Z → ℝ) (r : Z → ℝ) (i : I) (z : I → Z) (a : Z) :
    product p z * r a = product (update p i r) (update z i a) * p i (z i) :=
begin
  unfold product,
  rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase univ
    (λ j,update p i r j (update z i a j)) (mem_univ i)], dsimp only, rw [update_same,update_same],
  have E : (∏ j in univ.erase i,update p i r j (update z i a j)) =
      ∏ j in univ.erase i,p j (z j),
  { refine prod_congr rfl _,intros j h,
    have n := (mem_erase.mp h).1,rw [update_noteq n,update_noteq n] },
  rw [E],ring
end

lemma pair_avg (p : I → Z → ℝ) (r : Z → ℝ) (g : (I → Z) → Z → ℝ) :
   avg (product p) (λ z,avg r (g z)) =
   ∑ v : (I → Z) × Z, product p v.1 * r v.2 * g v.1 v.2 :=
by unfold avg;rw [←univ_product_univ,sum_product];simp_rw [mul_assoc,mul_sum]

lemma replace (p : I → Z → ℝ) (r : Z → ℝ) (i : I) (hp : law (p i))
    (F : (I → Z) → ℝ) :
    avg (product p) (λ z,avg r (λ a,F (update z i a))) =
    avg (product (update p i r)) F :=
begin
  rw [pair_avg p r (λ z a,F (update z i a))],
  have H := pair_avg (update p i r) (p i) (λ z _,F z),
  simp_rw [avg_const hp] at H,
  rw [H],
  let e : equiv.perm ((I → Z) × Z) := (undo i).to_perm _,
  refine fintype.sum_equiv e _ _ _,
  rintro ⟨z,a⟩,exact congr_arg (λ v,v*F (update z i a)) (mass_update p r i z a)
end

end transfer
end ds_audit
