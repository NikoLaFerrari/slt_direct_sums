/-
Question 1 for arbitrary discrete laws, including infinitely many atoms.
Joint predictors can use all the observations. No assumption of finiteness,
countability or parametrization is imposed on the concept index type.
-/
import .AtomicStage

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

variables {X H Y : Type} {p : X → ℝ} {r : ℕ}

abbreviation index (X H : Type) := finset X × finset H

lemma windows (X H : Type) :
    ∃ F : ultrafilter (index X H),
    tendsto prod.fst (F : filter (index X H)) at_top ∧
    ∀ c : finset H,∀ᶠ i in (F : filter (index X H)), c ⊆ (prod.snd i) :=
begin
  let F : ultrafilter (index X H) := ultrafilter.of at_top,
  have E : (F : filter (index X H)) ≤ at_top := ultrafilter.of_le _,
  refine ⟨F,tendsto_at_top.mpr _,_⟩,
  { intro s, apply E, exact eventually_at_top.mpr ⟨(s,∅),λ i hi,hi.1⟩ },
  { intro c, apply E, exact eventually_at_top.mpr ⟨(∅,c),λ i hi,hi.2⟩ }
end

def comparison (N I : Type) [fintype N] [fintype I] (r : ℕ) (T : H → X → Y) (p : X → ℝ) :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    (task N T).optimum p (1-t) ∧ (tasks N I T).optimum p (1-t^(r+1)) ∧
    (∀ A b,(tasks N I T).guarantee p (pure A) b → 1-t^(r+1) ≤ b) ∧
    ∃ A,(tasks N I T).guarantee p (pure A) (sharp r (kappa N p) t) ∧
      sharp r (kappa N p) t ≤ (1+(kappa N p)^r)*(1-t^(r+1))

theorem discrete_fixed_marginal (N I : Type) [fintype N] [fintype I]
    (hr : fintype.card I = r + 1) [nonempty H] [nonempty Y]
    (T : H → X → Y) (hp : probability p) :
    comparison N I r T p :=
begin
  obtain ⟨F,hF,hc⟩ := windows X H,
  have K : ∀ h : H,∀ᶠ i in (F : filter (index X H)),h ∈ (prod.snd i) :=
    λ h,(hc {h}).mono (λ i hi,hi (mem_singleton_self h)),
  have V : ∀ h : I → H,∀ᶠ i in (F : filter (index X H)),∀ j,h j ∈ (prod.snd i) :=
    λ h,(hc (univ.image h)).mono (λ i hi j,hi (mem_image_of_mem h (mem_univ j))),
  have S : ∀ᶠ i in (F : filter (index X H)), ∃ t,stage N I r T p (prod.fst i) (prod.snd i) t,
  { have E : tendsto (mass p) at_top (nhds 1) := hp.2,
    have u := classical.arbitrary H,
    filter_upwards [(E.comp hF).eventually (lt_mem_nhds zero_lt_one),K u] with i hi hu,
    exact stage_exists N I T hr hp hi ⟨u,hu⟩ },
  obtain ⟨f,hf⟩ := game.extract_eventually S,
  have e : ∀ᶠ i in (F : filter (index X H)),0 ≤ f i ∧ f i ≤ 1 :=
    hf.mono (λ i hi,hi.1),
  obtain ⟨t,h0,h1,ht⟩ := bounded_limit e,
  have h2 : tendsto (λ i,1-f i) (F : filter (index X H)) (nhds (1-t)) :=
    tendsto_const_nhds.sub ht,
  have h3 : tendsto (λ i,1-f i^(r+1)) (F : filter (index X H)) (nhds (1-t^(r+1))) :=
    tendsto_const_nhds.sub (ht.pow _),
  have h4 := sharp_cont r ((full_kappa N hp).comp hF) ht,
  have u := (task N T).estimate_limit hp hF K h2 (hf.mono (λ i hi,hi.2.1)),
  have v := (tasks N I T).estimate_limit hp hF V h3 (hf.mono (λ i hi,hi.2.2.1)),
  refine ⟨t,h0,h1,u,v,λ A b, v.2 (pure A) b (pure_channel A),_⟩,
  obtain ⟨A,hA⟩ := (tasks N I T).pure_bound_limit hp hF V h4 (hf.mono (λ i hi,hi.2.2.2)),
  exact ⟨A,hA,sharp_comparison (kappa_range N hp) h0 h1 r⟩
end

end atomic
end ds_audit
