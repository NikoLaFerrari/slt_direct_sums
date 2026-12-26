/-
The same class works simultaneously for every multiplicity,
and all mixtures of positive dimensions. The bounds also hold for
partial families, on traces with no undefined entries.
-/
import .Partial
noncomputable theory
namespace ds

theorem all_products :
  (∀ k : ℕ,(universal (k+1)).countable ∧ (universal (k+1)).dim (k+1) ∧
    (∀ F : family,F.at_most (k+1) → simulates (universal (k+1)) F) ∧
    (∀ F G : family,F.at_most (k+1) →
      simulates ((universal (k+1)).product G) (F.product G))) ∧
  (∀ a b : ℕ,((universal (a+1)).product (universal (b+1))).dim (high a b)) ∧
  (∀ (J : Type) (s : J) (l : list J), covers s l →
    (∀ k : J → ℕ, (∀ j,k j ≤ k s) →
      (tensor (λ j,universal (k j+1))).dim (many_max k s l)) ∧
    (∀ n : ℕ,(tensor (λ _ : J,universal (n+1))).dim (l.length*(n*2+1)+(n+1)))) ∧
  (∀ (J K : Type) (F : family) (m n k : ℕ),
    F.at_most (k+1) → size J (n+1) → size K (m+1) → m ≤ n →
    (tensor (λ _ : J,F)).shatters (width_power k n) →
    (tensor (λ _ : K,F)).dim (width_power k m)) ∧
  (∀ n k : ℕ, ∃ F : family,F.finite ∧ F.inhabited ∧ anchor F ∧ F.dim (k+1) ∧
    ∀ (m : ℕ) (J : Type), m ≤ n → size J (m+1) →
      (tensor (λ _ : J,F)).dim (width_power k m)) ∧
  (∀ (J : Type) (s : J) (l : list J) (k : J → ℕ), covers s l → (∀ j,k j ≤ k s) →
    (∀ m : ℕ,(∀ A : J → partial_family, (∀ j,(A j).dim (k j+1)) →
      (partial_family.product_of A).dim m → many_range k s l m) ∧
      (many_range k s l m → partial_family.examples k m)) ∧
    (∀ A : J → partial_family,(∀ j,(A j).at_most (k j+1)) →
      (partial_family.product_of A).at_most (many_max k s l))) :=
  ⟨λ k,⟨universal_countable _,universal_dim k,λ _ h,universal_all h,λ _ G h,universal_partner h G⟩,
   universal_pair,λ J s l h,⟨λ k d,universal_many h d,universal_power h⟩,
   λ J K F m n k,power_prefix,finite_powers,
   λ J s l k h d,⟨partial_family.spectrum h d,λ A,partial_family.upper h⟩⟩

end ds
