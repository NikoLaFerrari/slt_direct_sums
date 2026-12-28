/-
Graph-dimension theorems starting with the classifiers and their queried
reference labels. No finiteness assumption on either class for the bounds.
-/
import .GraphWalkBridge

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

theorem classifiers :
    (∀ a b n,attainable a b n ↔ cube a b n) ∧
    (∀ b,∃ C L : finset (finset ℕ), exactly (binary C) 1 ∧ exactly (binary L) b ∧
      exactly (tensor (binary C) (binary L)) (b+b+1)) ∧
    (∀ {H X Y D Z W : Type} {T : H → X → Y} {U : D → Z → W} {b : ℕ},
      at_most T 1 → at_most U b → at_most (tensor T U) (b+b+1)) ∧
    (∀ {H X Y D Z W : Type} {T : H → X → Y} {U : D → Z → W} {a b m t : ℕ} {N : finset ℕ},
      at_most T a → at_most U b → ∀ (x : ℕ → X × Z) (v : ℕ → Y × W),
      0 < m → 0 < t → m*t ≤ N.card → ∀ K : ℕ,
      2^K * (t+a).choose a * (patterns (tensor T U) N x v).card ≤
        (t+a).choose a * (growth N.card a * 2^N.card) +
        2^K * (2 * ((N.card+a).choose a *
          (cap N.card b (m*t+a) * growth (t+a) (2*K/m))))) :=
⟨reduction,walk_exact,λ H X Y D Z W T U b,walk_upper,
 λ H X Y D Z W T U a b m t N,classifier_bound⟩

end graph
end ds_audit
