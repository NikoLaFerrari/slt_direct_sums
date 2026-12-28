/-
The complete discrete comparison and a quantitative bound for its error term.
-/
import .AtomicTheorem
import .AtomicDecay

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

theorem fixed_marginal {H X Y : Type} [nonempty H] [nonempty Y] (N I : Type)
    [fintype N] [fintype I] (r : ℕ) (hr : fintype.card I = r + 1)
    (T : H → X → Y) {p : X → ℝ} (hp : probability p) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (task N T).optimum p (1-t) ∧ (tasks N I T).optimum p (1-t^(r+1)) ∧
      (∀ A b,(tasks N I T).guarantee p (pure A) b → 1-t^(r+1) ≤ b) ∧
      ∃ A,(tasks N I T).guarantee p (pure A) (sharp r (kappa N p) t) ∧
        sharp r (kappa N p) t ≤ (1+(kappa N p)^r)*(1-t^(r+1))) ∧
    (0 ≤ kappa N p ∧ kappa N p ≤ 1) ∧
    (∀ M : Type,∀ [h : fintype M], by exactI kappa (N ⊕ M) p ≤ kappa N p * kappa M p) ∧
    kappa bool p = (1+collision p)/2 ∧
    kappa N p ≤ ((1+collision p)/2)^(fintype.card N/2) ∧
    (∀ x y,0 < p x → 0 < p y → x ≠ y → (1+collision p)/2 < 1) :=
⟨discrete_fixed_marginal N I hr T hp,kappa_range N hp,λ M h,@split_kappa X p N M _ h hp,
  pair_kappa hp,geometric N hp,λ x y hx hy hne,strict_collision hp hx hy hne⟩

end atomic
end ds_audit
