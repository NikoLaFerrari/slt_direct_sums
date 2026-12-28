/-
Splitting ordered training positions into two blocks. Separate permutations
produce a subset of the full orbit. Thus reciprocal order counts and their
expectations are submultiplicative.
-/
import .AtomicStage

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

local attribute [-instance] sum.decidable_eq
variables {N I X : Type} [fintype N] [fintype I] {p : X → ℝ}

lemma orders_block (x : N ⊕ I → X) :
    orders (x ∘ sum.inl) * orders (x ∘ sum.inr) ≤ orders x :=
begin
  let e := equiv.sum_arrow_equiv_prod_arrow N I X,
  let f := (orbit (x ∘ sum.inl)).product (orbit (x ∘ sum.inr)),
  have h : f.image e.symm ⊆ orbit x,
  { intros u hu, obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hu,
    obtain ⟨ha,hb⟩ := mem_product.mp hab,
    dsimp only at ha hb,
    obtain ⟨σ,rfl⟩ := (orbit_iff _ _).mp ha,
    obtain ⟨τ,rfl⟩ := (orbit_iff _ _).mp hb,
    refine (orbit_iff _ _).mpr ⟨equiv.sum_congr σ τ,_⟩,
    funext j, cases j; refl },
  have g := card_le_of_subset h,
  rw [card_image_of_injective _ e.symm.injective] at g,
  dsimp only [f] at g, rw [card_product] at g, exact g
end

lemma order_congr_le (e : N ≃ I) (x : I → X) : orders (x ∘ e) ≤ orders x :=
begin
  let f : (N → X) → I → X := λ v,v ∘ e.symm,
  have hf : function.injective f,
  { intros u v h, funext j, have E := congr_fun h (e j),
    simpa [f] using E },
  have h : (orbit (x ∘ e)).image f ⊆ orbit x,
  { intros u hu, obtain ⟨a,ha,rfl⟩ := mem_image.mp hu,
    obtain ⟨σ,rfl⟩ := (orbit_iff _ _).mp ha,
    exact (orbit_iff _ _).mpr ⟨e.symm.trans (σ.trans e),rfl⟩ },
  have g := card_le_of_subset h,
  rw [card_image_of_injective _ hf] at g, exact g
end

lemma orders_reindex (e : N ≃ I) (x : I → X) : orders (x ∘ e) = orders x :=
begin
  apply le_antisymm (order_congr_le e x),
  have h := order_congr_le e.symm (x ∘ e),
  have E : (x ∘ e) ∘ e.symm = x := by ext; simp,
  rwa [E] at h
end

lemma finite_average (N : Type) [fintype N] [fintype X] (p : X → ℝ) :
   sample.kappa N p = ∑ x : N → X,weight p x / (orders x : ℝ) :=
by simp only [sample.kappa,finite_orders,weight,sample.iid]

lemma same_average [fintype X] (e : N ≃ I) (p : X → ℝ) :
    sample.kappa N p = sample.kappa I p :=
begin
  rw [finite_average,finite_average], symmetry,
  apply fintype.sum_equiv (equiv.arrow_congr e.symm (equiv.refl X)), intro x,
  change weight p x / (orders x : ℝ) = weight p (x ∘ e) / (orders (x ∘ e) : ℝ),
  rw [orders_reindex],
  have E : weight p (x ∘ e) = weight p x := equiv.prod_comp e (λ i,p (x i)),
  rw [E]
end

lemma split_average (N I : Type) [fintype N] [fintype I] [fintype X] (hp : law p) :
    sample.kappa (N ⊕ I) p ≤ sample.kappa N p * sample.kappa I p :=
begin
  rw [finite_average,finite_average,finite_average,sum_mul_sum],
  let e := equiv.sum_arrow_equiv_prod_arrow N I X,
  let a := λ x : N → X,weight p x / (orders x : ℝ),
  let b := λ x : I → X,weight p x / (orders x : ℝ),
  have E := equiv.sum_comp e (λ z,a z.1 * b z.2),
  rw [univ_product_univ],
  refine le_trans _ (le_of_eq E),
  refine sum_le_sum (λ x _,_),
  change weight p x / (orders x : ℝ) ≤
    (weight p (x ∘ sum.inl) / (orders (x ∘ sum.inl) : ℝ)) *
    (weight p (x ∘ sum.inr) / (orders (x ∘ sum.inr) : ℝ)),
  have h : weight p x = weight p (x ∘ sum.inl) * weight p (x ∘ sum.inr) :=
    fintype.prod_sum_type _,
  rw [div_mul_div_comm,← h,← nat.cast_mul],
  refine div_le_div_of_le_left (nn_weight ((finite_prob _).mpr hp) x) _ _,
  { rw [nat.cast_mul],
    exact mul_pos (zero_lt_one.trans_le (one_orders _)) (zero_lt_one.trans_le (one_orders _)) },
  { exact_mod_cast orders_block x }
end

end atomic
end ds_audit
