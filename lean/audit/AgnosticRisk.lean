/-
Q3, sharp classification and optimal one-sample excess on all finite laws.
X, Y and the indexing type H may themselves be infinite.
-/
import .AgnosticRename

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

/-- The sub-2/7 regimes, and the exact minimax excess within each one.
An input with two possible labels is just the nonsingleton hypothesis.
The last two implications consider all symbols, including unused ones. -/
theorem one_sample_risk (T : H → X → Y) [nonempty H] (ns : ∃ x, changes T x) :
    ((∃ L, below T L) ↔ regimes T) ∧
    ((∃ L v, guarantee T L v ∧ v < 2/7) ↔ regimes T) ∧
    (regimes T ↔ ∃ L, quarter T L) ∧
    ((¬ ∀ x, identifying T x) → ∀ L v, guarantee T L v → 1/4 ≤ v) ∧
    ((¬ ∀ x, identifying T x) → regimes T → optimum T (1/4)) ∧
    ((∀ x, identifying T x) → ∀ (fy : fintype Y), optimum T (alpha (@fintype.card Y fy))) ∧
    ((∀ x, identifying T x) → infinite Y → optimum T (1/4)) :=
begin
  obtain ⟨x,hx⟩ := ns,
  obtain ⟨classify,upper⟩ := one_sample_classification T,
  have qr : regimes T → ∃ L, guarantee T L (1/4),
  { intro hs, obtain ⟨L,hL⟩ := upper.mp hs, exact ⟨L,guarantee_quarter hL⟩ },
  refine ⟨classify,⟨_,_⟩,upper,λ bad L v g,shared_lower g bad,_,_,_⟩,
  { rintro ⟨L,v,g,hv⟩, exact classify.mp ⟨L,strict_bound g hv⟩ },
  { intro h, obtain ⟨L,g⟩ := qr h, exact ⟨L,1/4,g,by norm_num⟩ },
  { intros bad h, exact ⟨qr h,λ L v g,shared_lower g bad⟩ },
  { intros id f, letI := f, exact ⟨finite_upper id x,λ L v g,finite_lower g x hx⟩ },
  { intros id inf, letI := inf, exact ⟨qr (or.inl (λ y _,id y)),λ L v g,infinite_lower g x hx⟩ }
end

end agnostic
end ds_audit
