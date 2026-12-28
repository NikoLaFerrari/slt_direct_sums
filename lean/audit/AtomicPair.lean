/-
Evaluate the expected reciprocal for two training inputs exactly. The
collision probability is the sum of the squared individual atom masses.
-/
import .AtomicSplit

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

variables {X : Type} {p : X → ℝ}

lemma orders_two (x : bool → X) : orders x = if x tt = x ff then 1 else 2 :=
begin
  by_cases h : x tt = x ff,
  { have k : ∀ i j,x i = x j,
    { intros i j, cases i; cases j; simp [h] },
    have H : orbit x = {x},
    { ext y, rw [orbit_iff,mem_singleton],split,
      { rintro ⟨σ,rfl⟩, exact funext (λ i,k (σ i) i) },
      { rintro rfl, exact ⟨equiv.refl _,rfl⟩ } },
    rw [orders,H,card_singleton,if_pos h] },
  { have hi : function.injective x,
    { intros i j, cases i; cases j; simp [h,ne.symm h] },
    have G : function.injective (λ σ : equiv.perm bool,x ∘ σ),
    { intros u v H, apply equiv.ext, intro i,
      have f := congr_fun H i, exact hi f },
    rw [orders,orbit,card_image_of_injective _ G,card_univ,fintype.card_perm,
        fintype.card_bool,if_neg h], refl }
end

def pair_term (p : X → ℝ) (z : X × X) :=
  (p z.1*p z.2+(if z.1 = z.2 then p z.1^2 else 0))/2

local attribute [-instance] bool.decidable_eq
lemma pair_finite [fintype X] (hp : law p) :
    sample.kappa bool p = (1+∑ x,p x^2)/2 :=
begin
  rw [finite_average],
  have e : (∑ x : bool → X,weight p x / (orders x : ℝ)) = ∑ z,pair_term p z,
  { apply fintype.sum_equiv (equiv.bool_arrow_equiv_prod X), intro x,
    change _ = (p (x tt)*p (x ff)+(if x tt = x ff then p (x tt)^2 else 0))/2,
    rw [weight,fintype.prod_bool,orders_two],
    by_cases h : x tt = x ff,
    { rw [if_pos h,if_pos h,h], norm_num, ring },
    { rw [if_neg h,if_neg h], norm_num } },
  rw [e,← univ_product_univ,sum_product],
  have g : ∀ x,∑ y,pair_term p (x,y) = (p x + p x ^ 2)/2,
  { intro x, simp only [pair_term],
    rw [← sum_div,sum_add_distrib,←mul_sum,hp.2,mul_one],
    simp },
  simp_rw [g], rw [←sum_div,sum_add_distrib,hp.2]
end

def collision (p : X → ℝ) := ∑' x,p x^2

lemma sum_squares (hp : probability p) : has_sum (λ x,p x^2) (collision p) :=
begin
  have E : ∀ s : finset X, ∑ x in s,p x^2 ≤ 1,
  { intro s, refine le_trans (sum_le_sum (λ x _, _)) (prob_cap hp s),
    rw [sq], exact mul_le_of_le_one_right (hp.1 x) (prob_unit hp x) },
  obtain ⟨a,h,_⟩ := @cap_sum X (λ x,p x^2) 1 (λ x,sq_nonneg _) E, exact h.summable.has_sum
end

lemma pair_kappa (hp : probability p) : kappa bool p = (1+collision p)/2 :=
begin
  have T : tendsto (mass p) at_top (nhds 1) := hp.2,
  have H := sum_squares hp,unfold has_sum at H,
  have W : tendsto (λ s,∑ x : ↥(s : finset X),condition p s x^2)
      at_top (nhds (collision p / 1^2)) :=
  begin
    unfold condition,
    simp_rw [div_pow, ←sum_div],
    have G : ∀ s : finset X, (∑ i : ↥s,p (i : X) ^ 2) = ∑ i in s,p i ^ 2 :=
      λ s,sum_finset_coe (λ x,p x^2) s,
    simp_rw [G], exact H.div (T.pow 2) (by norm_num)
  end,
  rw [one_pow,div_one] at W,
  refine tendsto_nhds_unique (full_kappa bool hp)
    (show tendsto _ _ (nhds ((1+collision p)/2)),from _),
  have f : tendsto (λ s,(1+∑ x : ↥(s : finset X),condition p s x ^ 2)/2)
      at_top (nhds ((1+collision p)/2)) := (tendsto_const_nhds.add W).div_const 2,
  refine f.congr' _, filter_upwards [T.eventually (lt_mem_nhds zero_lt_one)] with s hs,
  exact (pair_finite (conditional_law hp hs)).symm
end

end atomic
end ds_audit
