/-
Independent draws with a finite set of positions. All positions, including
test inputs and different tasks, use the same fixed input law.
-/
import .AtomicLaw

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

variables {J X : Type} [fintype J] {p : X → ℝ}

def weight (p : X → ℝ) (x : J → X) := ∏ j, p (x j)
def mass (p : X → ℝ) (s : finset X) := ∑ x in s,p x
def box (J : Type) [fintype J] (s : finset X) : finset (J → X) :=
  fintype.pi_finset (λ _,s)

lemma nn_weight (hp : probability p) (x : J → X) : 0 ≤ weight p x :=
prod_nonneg (λ _ _,hp.1 _)

lemma box_sum (s : finset X) (f : (J → X) → ℝ) :
   (∑ x in box J s,f x) = ∑ x : J → ↥s,f (λ j,(x j).val) :=
begin
  symmetry,
  apply sum_bij (λ (x : J → ↥s) hx j, (x j).val),
  { intros x hx, exact fintype.mem_pi_finset.mpr (λ i,(x i).property) },
  { intros, refl },
  { intros x y hx hy g,
    exact funext (λ i,subtype.val_injective (congr_fun g i)) },
  { intros y hy, have h : ∀ i, y i ∈ s := fintype.mem_pi_finset.mp hy,
    exact ⟨λ i,⟨y i,h i⟩,mem_univ _,rfl⟩ }
end

lemma weight_box (J : Type) [fintype J] (s : finset X) (p : X → ℝ) :
    ∑ x in box J s,weight p x = (mass p s)^fintype.card J :=
begin
  rw [box_sum],
  have E := separate (λ (_ : J) (i : ↥s),p (i : X)),
  have G : (∑ i : ↥s,p (i : X)) = mass p s := sum_finset_coe p s,
  simp_rw [G,prod_const,card_univ] at E,
  exact E
end

lemma box_covers (u : finset (J → X)) :
    ∃ a : finset X,∀ s : finset X,a ⊆ s → u ⊆ box J s :=
begin
  refine ⟨u.bUnion (λ x,univ.image x),_⟩,
  intros s h x hx,
  exact fintype.mem_pi_finset.mpr
    (λ i,h (mem_bUnion.mpr ⟨x,hx,mem_image_of_mem x (mem_univ i)⟩))
end

lemma cofinal_boxes (J X : Type) [fintype J] :
   tendsto (box J : finset X → finset (J → X)) at_top at_top :=
  tendsto_at_top.mpr (λ u,eventually_at_top.mpr (box_covers u))

lemma weight_limit (hp : probability p) (J : Type) [fintype J] :
   tendsto (λ s,∑ x in box J s,weight p x) at_top (nhds 1) :=
begin
  simp_rw [weight_box],
  have h : tendsto (mass p) at_top (nhds 1) := hp.2,
  simpa only [one_pow] using h.pow (fintype.card J)
end

lemma word_prob (hp : probability p) (J : Type) [fintype J] :
    probability (weight p : (J → X) → ℝ) :=
begin
  have E : ∀ f : finset (J → X), ∑ x in f,weight p x ≤ 1,
  { intro f, obtain ⟨s,h⟩ := box_covers f,
    have b : ∑ x in f,weight p x ≤ ∑ x in box J s,weight p x :=
      sum_le_sum_of_subset_of_nonneg (h s (subset_refl _)) (λ x _ _,nn_weight hp x),
    rw [weight_box] at b,
    exact b.trans (pow_le_one _ (sum_nonneg (λ i _,hp.1 i)) (prob_cap hp s)) },
  obtain ⟨a,ha,hu⟩ := @cap_sum (J → X) (weight p) 1 (λ x,nn_weight hp x) E,
  have g : tendsto (λ s,∑ x in box J s,weight p x) at_top (nhds a) :=
    (show tendsto _ at_top (nhds a), from ha).comp (cofinal_boxes J X),
  have k := tendsto_nhds_unique g (weight_limit hp J),
  exact ⟨nn_weight hp, k ▸ ha⟩
end

def condition (p : X → ℝ) (s : finset X) (x : ↥s) := p x / mass p s

lemma conditional_law (hp : probability p) {s : finset X} (hs : 0 < mass p s) :
    law (condition p s) :=
begin
  refine ⟨λ i, div_nonneg (hp.1 i) hs.le,_⟩,
  have G : (∑ i : ↥s,p (i : X)) = mass p s := sum_finset_coe p s,
  unfold condition, rw [← sum_div,G],
  exact div_self hs.ne'
end

lemma normalize (p : X → ℝ) {s : finset X} (hs : 0 < mass p s) (x : J → ↥s) :
    weight p (λ j, (x j).val) = mass p s ^ fintype.card J * weight (condition p s) x :=
begin
  unfold weight condition,
  rw [prod_div_distrib,prod_const,card_univ],
  exact (mul_div_cancel' _ (pow_ne_zero _ hs.ne')).symm
end

end atomic
end ds_audit
