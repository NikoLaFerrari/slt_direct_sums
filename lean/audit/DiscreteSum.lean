/-
Bounded test functions on the countable product are summable against its
probabilities. Exhaustion by finite boxes gives their exact expectations.
-/
import .DiscreteBox

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve

open filter
variables {I : Type} {p : I → ℝ} {d : ℕ}

lemma weight_nn (hp : discrete p) (x : fin d → I) : 0 ≤ weight p x :=
  prod_nonneg (λ i _,hp.1 _)

lemma box_cap (hp : discrete p) (d : ℕ) (s : finset I) :
  ∑ x in box d s,weight p x ≤ 1 :=
begin
  rw [weight_box],
  exact pow_le_one d (sum_nonneg (λ i _,hp.1 i))
    (sum_le_has_sum s (λ i _,hp.1 i) hp.2)
end

lemma dominated (hp : discrete p) {f : (fin d → I) → ℝ}
    (lo : ∀ x,0 ≤ f x) (hi : ∀ x,f x ≤ weight p x) : summable f :=
begin
  let g : finset (fin d → I) → ℝ := λ u,∑ x in u,f x,
  have top : bdd_above (set.range g),
  { refine ⟨1,_⟩,
    rintro a ⟨u,rfl⟩, obtain ⟨s,e⟩ := box_covers u,
    have E : g u ≤ ∑ x in box d s,f x :=
      sum_le_sum_of_subset_of_nonneg (e s (subset_refl _)) (λ x _ _,lo x),
    exact E.trans ((sum_le_sum (λ x _,hi x)).trans (box_cap hp d s)) },
  exact ⟨_,has_sum_of_is_lub_of_nonneg _ lo (is_lub_cSup (set.range_nonempty g) top)⟩
end

lemma word_limit (hp : discrete p) (d : ℕ) :
   tendsto (λ s,∑ x in box d s,weight p x) at_top (nhds 1) :=
begin
  simp_rw [weight_box],
  have h := hp.2, unfold has_sum at h,
  simpa only [one_pow] using h.pow d
end

lemma iid_law (hp : discrete p) (d : ℕ) :
   discrete (weight p : (fin d → I) → ℝ) :=
begin
  have E : summable (weight p : (fin d → I) → ℝ) :=
    @dominated I p d hp (weight p) (λ x,weight_nn hp x) (λ x,le_refl _),
  have G := E.has_sum,
  have k := tendsto_nhds_unique (box_limit G) (word_limit hp d),
  exact ⟨weight_nn hp, k ▸ G⟩
end

lemma pass_limit (hp : discrete p) {g : (fin d → I) → ℝ} (hg : summable g) {L : ℝ}
    (h : ∀ s,∑ x in box d s,g x ≤ L * ∑ x in box d s,weight p x) :
    ∑' x,g x ≤ L :=
begin
  have t := (box_limit (iid_law hp d).2).const_mul L,
  have E := le_of_tendsto_of_tendsto' (box_limit hg.has_sum) t h,
  rwa [mul_one] at E
end

end curve

end agnostic
end ds_audit
