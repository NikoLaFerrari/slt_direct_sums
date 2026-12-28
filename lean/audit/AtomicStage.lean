/-
For each finite input window retain finitely many of the original targets
and condition the one-column input law. The finite theorem supplies the
randomized values and one simultaneous order-based deterministic guarantee.
-/
import .AtomicRestrict
import .AtomicSharp

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

variables {N I H X Y : Type} [fintype N] [fintype I] {p : X → ℝ}
variables {s : finset X} {c : finset H} {r : ℕ}

def stage (N I : Type) [fintype N] [fintype I] (r : ℕ)
    (T : H → X → Y) (p : X → ℝ) (s : finset X) (c : finset H) (t : ℝ) :=
  (0 ≤ t ∧ t ≤ 1) ∧
  (task N T).estimate p s (λ h,h ∈ c) (1-t) ∧
  (tasks N I T).estimate p s (λ h,∀ i,h i ∈ c) (1-t^(r+1)) ∧
  (tasks N I T).pure_bound p s (λ h,∀ i,h i ∈ c)
    (sharp r (sample.kappa N (condition p s)) t)

lemma stage_exists (N I : Type) [fintype N] [fintype I]
    (T : H → X → Y) (hr : fintype.card I = r + 1) (hp : probability p)
    (hs : 0 < mass p s) (hc : c.nonempty) :
    ∃ t, stage N I r T p s c t :=
begin
  have hn : s.nonempty,
  { by_contra e, have h := not_nonempty_iff_eq_empty.mp e,
    rw [h,mass,sum_empty] at hs, exact (lt_irrefl (0:ℝ)) hs },
  obtain ⟨x,hx⟩ := hn, obtain ⟨k,hk⟩ := hc,
  letI : nonempty ↥s := ⟨⟨x,hx⟩⟩,
  letI : nonempty ↥c := ⟨⟨k,hk⟩⟩,
  letI : nonempty ↥(names T s c) := ⟨truncate T s c ⟨k,hk⟩ ⟨x,hx⟩⟩,
  obtain ⟨t,h0,h1,h2,h3,_,_⟩ :=
    sample.finite_fixed_marginal N I r hr (truncate T s c) (conditional_law hp hs),
  have hw := conditional_law hp hs,
  have h4 := sharp_implementation (sample.unif (condition p s) (truncate T s c))
    (sample.experiment_law hw _) (λ k,sample.reciprocal_orders (truncate T s c) k hw) h0 h2 hr,
  have M := many_model N I T hp hs c,
  exact ⟨t,⟨h0,h1⟩,finite_estimate (one_model N T hp hs c) h2,finite_estimate M h3,
    finite_action M h4⟩
end

lemma full_kappa (N : Type) [fintype N] (hp : probability p) :
    tendsto (λ s,sample.kappa N (condition p s)) at_top (nhds (kappa N p)) :=
begin
  have T : tendsto (mass p) at_top (nhds 1) := hp.2,
  have G := (limit_kappa N hp).div (T.pow (fintype.card N))
    (show (1:ℝ)^fintype.card N ≠ 0, by simp),
  rw [one_pow,div_one] at G,
  refine G.congr' _,
  filter_upwards [T.eventually (lt_mem_nhds zero_lt_one)] with i hi,
  exact mul_div_cancel_left _ (pow_ne_zero _ (ne_of_gt hi))
end

end atomic
end ds_audit
