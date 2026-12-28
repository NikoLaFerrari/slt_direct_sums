/-
Adversarial precision for the two structural cases of Q3. The law of
an ordered record may have countably many atoms, also in the square.
-/
import .ProfileBounds

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve
open symbol

/-- For q labels write a = 1/(4q), or a = 0 for infinitely many.
The full marginal curve has minimum distance a between opposite classes.
After appending the first value of the square the minimum is 1/12+4a².
The lower bounds need only the respective first observations. The upper
bounds exhibit one pair for all sample sizes and a common noisy report.
When the two exact marginal curves agree the square gap rises to 1/4. -/
theorem precision :
    (∀ (H X Y : Type) [z : nonempty H] (T : H → X → Y) (_ : ∃ x,changes T x),
      ((∃ v,value T 1 v ∧ v < 2/7) ↔ regimes T) ∧
      ((¬ ∀ x,identifying T x) → ∀ v, value T 1 v → 1/4 ≤ v) ∧
      ((¬ ∀ x,identifying T x) → regimes T → achieved T (1/4)) ∧
      ((∀ x,identifying T x) → ∀ f : fintype Y, achieved T (alpha (@fintype.card Y f))) ∧
      ((∀ x,identifying T x) → infinite Y → achieved T (1/4)) ∧
      (∀ _f : fintype Y,(∀ x,identifying T x) ↔ ∃ v,value T 1 v ∧ v < 1/4) ∧
      ((∀ x,identifying T x) ↔ ∃ v, value (tensor T) 1 v ∧ v ≤ 1/4) ∧
      ((¬ ∀ x,identifying T x) → ∀ v, value (tensor T) 1 v → 1/3 ≤ v) ∧
      (tracks T → (¬at_least_three T → achieved (tensor T) (1/3)) ∧
        (at_least_three T → achieved (tensor T) (1/2)))) ∧
    (∀ (H X Y K U V : Type) [z : nonempty H] [w : nonempty K]
      (T : H → X → Y) (S : K → U → V) (_ : opposite T S),
      (∀ a d : ℝ,gap Y a →
        (close_at T S 1 d → a ≤ d) ∧
        (close_at (tensor T) (tensor S) 1 d → enhanced a ≤ d)) ∧
      (∀ (f : fintype Y) (q : ℕ) (d : ℝ), @fintype.card Y f ≤ q →
        (close_at T S 1 d → 1/(4*(q:ℝ)) ≤ d) ∧
        (close_at (tensor T) (tensor S) 1 d → 1/12+1/(4*(q:ℝ)^2) ≤ d)) ∧
      (∀ d : ℝ, close_at (tensor T) (tensor S) 1 d → 1/12 ≤ d) ∧
      (function.injective T →
        (¬several H ∨ ∃ f : fintype Y,@fintype.card Y f ≤ 2) →
          ∀ d : ℝ, close_at T S 2 d → 5/216 ≤ d) ∧
      (function.injective T → function.injective S →
        (same_value T S 1 ∧ same_value T S 2) →
        achieved T (1/4) ∧ achieved S (1/4) ∧
          achieved (tensor T) (1/4) ∧ achieved (tensor S) (1/2) ∧
          ∀ ε : ℝ,common (tensor T) (tensor S) 1 ε ↔ 1/8 ≤ ε)) ∧
    (∀ (Y : Type) (a : ℝ), gap Y a → rich Y →
      a < enhanced a ∧ marginal_pair Y a ∧ augmented_pair Y (enhanced a) ∧
      ∀ ε : ℝ,(hidden Y ε ↔ a/2 ≤ ε) ∧ (hidden_joint Y ε ↔ enhanced a/2 ≤ ε)) :=
begin
  refine ⟨_,_,_⟩,
  { intros H X Y z T ns,letI := z,
    obtain ⟨a,b,c,d,e,f⟩ := single_values T ns,
    exact ⟨a,b,c,d,e,f,square_values T ns⟩ },
  { intros H X Y K U V z w T S op,letI := z,letI := w,
    refine ⟨λ a d h,⟨lower_marginal h op,lower_square h op⟩,_,
      λ d,arbitrary_labels op,_,λ i j,exact_price i j op⟩,
    { intros f q d h,letI := f,exact budget_lower op q h },
    { rintro i (few|⟨f,h⟩) d g,
      { exact binary_gap op i few g },
      { letI := f,exact binary_gap op i (binary_budget op i h) g } } },
  { intros Y a h e,
    exact ⟨improved a,attain_marginal h e,attain_augmented h e,λ ε,threshold h e⟩ }
end

end curve
end agnostic
end ds_audit
