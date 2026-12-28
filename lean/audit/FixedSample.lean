/-
Q1 for an arbitrary finite domain, label space and target class. The bound
starts with i.i.d. raw observations, including repeated training inputs.
-/
import .Sample
noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace sample

variables {N X Y H : Type} [fintype N] [fintype X] [fintype Y]

lemma size_orders (T : H → X → Y) (h : H) (x : N → X) (t : X) :
  fibers.size cls (cls (labeled T h x t)) = orders x :=
begin
  let S := {z : obs N X Y // cls z = cls (labeled T h x t)},
  let U := {u : N → X // ∃ σ : equiv.perm N, x ∘ σ = u},
  have h₁ : ∀ z : S, ∃ σ : equiv.perm N, x ∘ σ = z.val.1,
  { intro z, obtain ⟨σ,hs⟩ := (same_iff _ _).mp z.property.symm,
    exact ⟨σ,congr_arg prod.fst hs⟩ },
  have h₂ : ∀ u : U, cls (labeled T h u.val t) = cls (labeled T h x t),
  { rintro ⟨u,σ,rfl⟩, symmetry, exact (same_iff _ _).mpr ⟨σ,rfl⟩ },
  let e : S ≃ U :=
  { to_fun := λ z, ⟨z.val.1,h₁ z⟩,
    inv_fun := λ u,⟨labeled T h u.val t,h₂ u⟩,
    left_inv := begin
      intro z, apply subtype.ext,
      change labeled T h z.val.1 t = z.val,
      obtain ⟨σ,hs⟩ := (same_iff _ _).mp z.property.symm,
      rw [← hs], refl
    end,
    right_inv := λ u, subtype.ext rfl },
  unfold fibers.size orders,
  exact fibers.card_with _ _ e
end

lemma reciprocal_orders (T : H → X → Y) (h : H) {D : X → ℝ} (hD : law D) :
  (∑ z : obs N X Y, experiment D T h z / (fibers.size cls (cls z) : ℝ)) = kappa N D :=
begin
  simp only [div_eq_mul_inv],
  rw [integrate D T h (λ z : obs N X Y,(fibers.size cls (cls z) : ℝ)⁻¹)],
  unfold kappa, refine sum_congr rfl (λ x _, _),
  simp_rw [size_orders T h x],
  rw [← sum_mul,← mul_sum,hD.2,mul_one,div_eq_mul_inv]
end

/-- Finite fixed-marginal theorem. For a finite target family T and
    arbitrary input law D, the randomized value tensorizes exactly and
    one deterministic rule pays at most the factor 1 + κ^(|I|-1).
    The rule accepts only the actual training data and the test inputs. -/
theorem finite_fixed_marginal (N I : Type) [fintype N] [fintype I] (r : ℕ)
  (hr : fintype.card I = r + 1) [fintype H] [nonempty H] [nonempty Y]
  (T : H → X → Y) {D : X → ℝ} (hD : law D) :
  comparison I (experiment D T : H → obs N X Y → ℝ) (test T) (kappa N D) r :=
  shuffle_product I r hr (experiment_law hD T) (unif D T)
    (λ h, reciprocal_orders T h hD)

end sample
end ds_audit
