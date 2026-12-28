/-
Finite product theorem in success form. The two directions accept
separate one-column bounds and do not assume a minimax saddle point.
-/
import .Minimax

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit

variables {Z H Y I : Type} [fintype Z] [fintype Y] [fintype H] [fintype I]

lemma power_gain {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (hb : b ≤ 1) (r : ℕ) :
  b^r - a^r ≤ (r:ℝ)*(b-a) :=
begin
  induction r with n ih,
  { simp },
  { have h₁ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (pow_le_pow_of_le_left ha h n)),
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_one n ha (h.trans hb)) (sub_nonneg.mpr h),
    rw [pow_succ b, pow_succ a, nat.cast_succ],
    linarith only [ih,h₁,h₂] }
end

lemma amplified {a b c : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1)
  (h₁ : a^n < c) (h₂ : c ≤ b^n) :
  a + (c - a^n) / ((n:ℝ)+1) ≤ b :=
begin
  have h : a ≤ b,
  { by_contra v,
    exact not_le_of_gt h₁ (h₂.trans (pow_le_pow_of_le_left hb (le_of_not_ge v) _)) },
  rw [←le_sub_iff_add_le', div_le_iff (show 0 < (n:ℝ)+1, by positivity)],
  linarith [power_gain ha h hb' n]
end

lemma weighted_range {π a : H → ℝ} (hπ : law π) (h : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
  0 ≤ (∑ i, π i * a i) ∧ (∑ i, π i * a i) ≤ 1 :=
begin
  refine ⟨sum_nonneg (λ i _, mul_nonneg (hπ.1 _) (h i).1),_⟩,
  refine le_trans (sum_le_sum (λ i _, _)) (le_of_eq hπ.2),
  exact mul_le_of_le_one_right (hπ.1 _) (h i).2
end

variables [nonempty H] [nonempty Y]
variables {w : H → Z → ℝ} {f : H → Z → Y}

/-- No unrestricted product kernel can beat the product guarantee.
    Both target and observation spaces are finite. -/
theorem product_converse {s : ℝ} (hs₀ : 0 ≤ s)
  (hw : ∀ h, law (w h))
  (hs : ∀ p : Z → Y → ℝ, (∀ z, law (p z)) → ∃ h, score w f p h ≤ s)
  {Q : (I → Z) → (I → Y) → ℝ} (hQ : ∀ z, law (Q z)) :
  ∃ h, success w f Q h ≤ s^fintype.card I :=
begin
  by_contra hn,
  obtain ⟨h₀,_,hmin⟩ := exists_min_image univ (success w f Q) univ_nonempty,
  let c := success w f Q h₀,
  let n := fintype.card I,
  have h₀' : s^n < c := lt_of_not_ge (λ v, hn ⟨h₀,v⟩),
  let t := s + (c - s^n) / ((n:ℝ)+1),
  have hst : s < t := lt_add_of_pos_right s
    (div_pos (sub_pos.mpr h₀') (by positivity)),
  have hg : guarantees w f t,
  { intros π hπ,
    obtain ⟨p,hp,u,hu,hu'⟩ := weighted_best π w f,
    obtain ⟨b,hb⟩ := finite_prior f hπ hw hQ hu,
    rw [←hu'] at hb,
    have hj := weighted_range hπ (score_range f hw hp),
    refine ⟨p,hp,amplified hs₀ hj.1 hj.2 h₀' _⟩,
    exact (hmin b (mem_univ _)).trans hb },
  let a : H := classical.choice ‹nonempty H›,
  obtain ⟨p,hp,ht⟩ := hg _ (law_point a),
  have ht' : t ≤ 1 := ht.trans (weighted_range (law_point a) (score_range f hw hp)).2,
  exact not_le_of_gt hst (finite_minimax hw (hs₀.trans hst.le) ht' hg hs)
end

/-- Two-sided finite version of the deterministic comparison in Q1.
    The actual observation after sorting is z. Conditional on it there
    are K(z) equiprobable orders, with constant expected inverse κ.
    The first conclusion quantifies over arbitrary joint randomized
    predictions. The constructed deterministic decoder in the second
    conclusion has only the joint order index as additional input. -/
theorem fixed_product (I : Type) [fintype I] (r : ℕ) (hr : fintype.card I = r + 1)
  {e κ : ℝ} {K : Z → ℕ} (hw : ∀ h, law (w h)) (hk : ∀ z, 0 < K z)
  (he : 0 ≤ e) (hE : e ≤ 1)
  (hκ : ∀ h, ∑ z, w h z/(K z : ℝ) = κ)
  (hu : ∃ p : Z → Y → ℝ, (∀ z, law (p z)) ∧ ∀ h, 1-e ≤ score w f p h)
  (hl : ∀ p : Z → Y → ℝ, (∀ z, law (p z)) → ∃ h, score w f p h ≤ 1-e) :
  (∀ Q : (I → Z) → (I → Y) → ℝ, (∀ z, law (Q z)) →
    ∃ h, (1-(1-e)^(r+1)) ≤ 1-success w f Q h) ∧
  (∃ A : decoder I Y K, ∀ h : I → H,
    1-success w f (λ z, guess (A z)) h ≤
      (1+κ^r)*(1-(1-e)^(r+1))) :=
begin
  split,
  { intros Q hQ,
    obtain ⟨h,hb⟩ := product_converse (sub_nonneg.mpr hE) hw hl hQ,
    rw [hr] at hb,
    exact ⟨h,sub_le_sub_left hb _⟩ },
  let h₀ : H := classical.choice ‹nonempty H›,
  have k₁ : 0 ≤ κ,
  { rw [←hκ h₀], exact sum_nonneg (λ z _,div_nonneg ((hw h₀).1 z) (nat.cast_nonneg _)) },
  have k₂ : κ ≤ 1,
  { rw [←hκ h₀],
    refine le_trans (sum_le_sum (λ z _, _)) (le_of_eq (hw h₀).2),
    exact div_le_self ((hw h₀).1 _) (by exact_mod_cast (show 1 ≤ K z, from hk z)) },
  obtain ⟨p,hp,hp'⟩ := hu,
  obtain ⟨A,hA⟩ := order_decoder I hw hp hk hE hκ hp',
  refine ⟨A,λ h,_⟩,
  have hv := hA h, rw [hr] at hv,
  linarith only [hv,succ_gap k₁ k₂ he hE r]
end

end ds_audit
