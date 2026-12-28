/-
The finer deterministic estimate from the relative rounding argument. Use
the actual randomized single-task rule after averaging over its orders.
-/
import .AtomicOrders

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

def sharp (r : ℕ) (κ t : ℝ) :=
  1-t^(r+1)+(κ^(r+1)-max (κ-(1-t)) 0 ^ (r+1))

variables {Z B H Y I : Type} [fintype Z] [fintype B] [fintype Y] [fintype H] [fintype I]

lemma sharp_implementation {w : H → Z → ℝ} {f : H → Z → Y} {π : Z → B} {s : B → Z}
    (unif : fibers.uniform π s w f) (hw : ∀ h,law (w h))
    {κ t : ℝ} (hκ : ∀ h,∑ z,w h z / (fibers.size π (π z) : ℝ) = κ)
    (ht : 0 ≤ t) (opt : optimal w f t)
    {r : ℕ} (hr : fintype.card I = r + 1) :
    ∃ A : (I → Z) → (I → Y),∀ h,
    1-success w f (λ z,point (A z)) h ≤ sharp r κ t :=
begin
  have hc : ∀ h, ∑ b,fibers.mass π w h b / (fibers.size π b : ℝ) = κ :=
    λ h, (fibers.reciprocal π w h).trans (hκ h),
  obtain ⟨p,hp,h⟩ := opt.1,
  have hs : ∀ a,1-(1-t) ≤
      score (fibers.mass π w) (λ a b,f a (s b)) (fibers.mean π p) a,
  { intro a, rw [fibers.score_mean unif], linarith [h a] },
  obtain ⟨D,hD⟩ := order_decoder I (fibers.mass_law π hw)
    (fibers.mean_law unif hp) (fibers.size_pos unif) (sub_le_self 1 ht) hc hs,
  obtain ⟨A,hA⟩ := fibers.implement unif D,
  refine ⟨A,λ a,_⟩,
  have k := hD a, rw [hr,show (1:ℝ)-(1-t)=t,by ring] at k,
  rw [hA,sharp], linarith only [k]
end

lemma sharp_cont {L : Type} {F : filter L} {a b : L → ℝ} {u v : ℝ}
    (r : ℕ) (ha : tendsto a F (nhds u)) (hb : tendsto b F (nhds v)) :
    tendsto (λ l,sharp r (a l) (b l)) F (nhds (sharp r u v)) :=
begin
  unfold sharp,
  exact (tendsto_const_nhds.sub (hb.pow (r+1))).add ((ha.pow _).sub
    (((ha.sub (tendsto_const_nhds.sub hb)).max tendsto_const_nhds).pow (r+1)))
end

lemma kappa_range (N : Type) [fintype N] {X : Type} {p : X → ℝ} (hp : probability p) :
    0 ≤ kappa N p ∧ kappa N p ≤ 1 :=
begin
  have h := total_kappa N hp, split,
  { exact ge_of_tendsto h (eventually_of_forall (λ s,sum_nonneg (λ x _,
      div_nonneg (nn_weight hp _) (zero_le_one.trans (one_orders x))))) },
  { exact le_of_tendsto_of_tendsto' h (word_prob hp N).2
      (λ s,sum_le_sum (λ x _,div_le_self (nn_weight hp _) (one_orders x))) }
end

lemma sharp_comparison {κ t : ℝ} (hκ : 0 ≤ κ ∧ κ ≤ 1) (ht : 0 ≤ t) (h1 : t ≤ 1) (r : ℕ) :
    sharp r κ t ≤ (1+κ^r)*(1-t^(r+1)) :=
begin
  have H := succ_gap hκ.1 hκ.2 (sub_nonneg.mpr h1) (sub_le_self 1 ht) r,
  rw [show (1:ℝ)-(1-t) = t,by ring] at H,
  unfold sharp, linarith only [H]
end

end atomic
end ds_audit
