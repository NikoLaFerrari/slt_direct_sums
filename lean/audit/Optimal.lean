/-
Attainment for every finite observation experiment. The compact set uses a
single scalar lower bound on success, so no continuity of an optimizer or
hypothesis selection is needed.
-/
import .FixedProduct
import topology.instances.real
import topology.algebra.order.compact

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit

variables {Z H Y I : Type} [fintype Z] [fintype Y] [fintype H] [fintype I]

def feasible (w : H → Z → ℝ) (f : H → Z → Y) : set ((Z → Y → ℝ) × ℝ) :=
  (set.Icc 0 1 ∩ (⋂ z : Z, {x | ∑ y, x.1 z y = 1})) ∩
    (⋂ h : H, {x | x.2 ≤ score w f x.1 h})

lemma feasible_iff (w : H → Z → ℝ) (f : H → Z → Y) (p : Z → Y → ℝ) (t : ℝ) :
  (p,t) ∈ feasible w f ↔
    (∀ z, law (p z)) ∧ 0 ≤ t ∧ t ≤ 1 ∧ ∀ h, t ≤ score w f p h :=
begin
  simp only [feasible,set.mem_inter_iff,set.mem_Icc,set.mem_Inter,set.mem_set_of_eq],
  split,
  { rintro ⟨⟨⟨⟨hp,ht⟩,⟨hp',ht'⟩⟩,h1⟩,h2⟩,
    exact ⟨λ z,⟨hp z,h1 z⟩,ht,ht',h2⟩ },
  { rintro ⟨hp,ht,ht',h⟩,
    exact ⟨⟨⟨⟨λ z, (hp z).1,ht⟩,⟨λ z, (hp z).le_one,ht'⟩⟩,λ z, (hp z).2⟩,h⟩ }
end

lemma compact_feasible (w : H → Z → ℝ) (f : H → Z → Y) : is_compact (feasible w f) :=
begin
  have heval : ∀ z y, continuous (λ x : (Z → Y → ℝ) × ℝ, x.1 z y) :=
    λ z y, (continuous_apply_apply z y).comp continuous_fst,
  refine is_compact.inter_right (is_compact.inter_right is_compact_Icc _) _,
  { exact is_closed_Inter (λ z, is_closed_eq
      (continuous_finset_sum _ (λ y _, heval z y)) continuous_const) },
  { exact is_closed_Inter (λ h, is_closed_le continuous_snd
      (continuous_finset_sum _ (λ z _, continuous_const.mul (heval z (f h z))))) }
end

def optimal (w : H → Z → ℝ) (f : H → Z → Y) (s : ℝ) : Prop :=
  (∃ p : Z → Y → ℝ, (∀ z, law (p z)) ∧ ∀ h, s ≤ score w f p h) ∧
  (∀ p : Z → Y → ℝ, (∀ z, law (p z)) → ∃ h, score w f p h ≤ s)

variables [nonempty H] [nonempty Y]
variables {w : H → Z → ℝ} {f : H → Z → Y}

lemma optimum (hw : ∀ h, law (w h)) (f : H → Z → Y) :
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ optimal w f s :=
begin
  have hn : (feasible w f).nonempty,
  { let y : Y := classical.choice ‹nonempty Y›,
    let p : Z → Y → ℝ := λ _, point y,
    have hp : ∀ z, law (p z) := λ _, law_point _,
    exact ⟨(p,0),(feasible_iff _ _ _ _).mpr
      ⟨hp,le_rfl,zero_le_one,λ h, (score_range f hw hp h).1⟩⟩ },
  obtain ⟨⟨p,t⟩,hp,ht⟩ := (compact_feasible w f).exists_forall_ge hn continuous_snd.continuous_on,
  obtain ⟨hp,h₀,h₁,h⟩ := (feasible_iff _ _ _ _).mp hp,
  refine ⟨t,h₀,h₁,⟨p,hp,h⟩,λ q hq,_⟩,
  obtain ⟨u,_,hu⟩ := exists_min_image univ (score w f q) univ_nonempty,
  have hs := score_range f hw hq u,
  exact ⟨u,ht (q,score w f q u) ((feasible_iff _ _ _ _).mpr
    ⟨hq,hs.1,hs.2,λ h, hu h (mem_univ h)⟩)⟩
end

lemma randomized_power {s : ℝ} (hw : ∀ h, law (w h)) (hs : 0 ≤ s)
  (ho : optimal w f s) :
  optimal (independent w : (I → H) → (I → Z) → ℝ) (answer f) (s^fintype.card I) :=
begin
  refine ⟨_,λ Q hQ,product_converse hs hw ho.2 hQ⟩,
  obtain ⟨p,hp,h⟩ := ho.1,
  refine ⟨λ z y, ∏ i,p (z i) (y i),λ z,law.prod (λ i : I, hp (z i)),λ a,_⟩,
  have t := separate_mul (λ i z, w (a i) z) (λ i z, p z (f (a i) z)),
  exact (pow_le_prod hs (λ i, h (a i))).trans_eq t.symm
end

/-- Both product comparisons from the data (w,f,K) of a finite experiment.
    The single-experiment minimax value is attained. The lower bound is
    against every deterministic decoder, and the randomized value is exact. -/
theorem optimal_product (I : Type) [fintype I] (r : ℕ) (hr : fintype.card I = r + 1)
  (f : H → Z → Y) {κ : ℝ} {K : Z → ℕ} (hw : ∀ h, law (w h)) (hk : ∀ z, 0 < K z)
  (hκ : ∀ h, ∑ z, w h z/(K z : ℝ) = κ) :
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ optimal w f s ∧
    optimal (independent w : (I → H) → (I → Z) → ℝ) (answer f) (s^(r+1)) ∧
    (∀ A : decoder I Y K, ∃ h : I → H,
      1-s^(r+1) ≤ 1-success w f (λ z, guess (A z)) h) ∧
    (∃ A : decoder I Y K, ∀ h : I → H,
      1-success w f (λ z, guess (A z)) h ≤ (1+κ^r)*(1-s^(r+1))) :=
begin
  obtain ⟨s,h₀,h₁,ho⟩ := optimum hw f,
  have he : 1 - (1 - s) = s := by ring,
  have hrand : optimal (independent w : (I → H) → (I → Z) → ℝ)
    (answer f) (s^fintype.card I) := randomized_power hw h₀ ho,
  rw [hr] at hrand,
  have hu := ho.1, have hl := ho.2,
  rw [← he] at hu hl,
  have h := fixed_product I r hr hw hk (sub_nonneg.mpr h₁) (sub_le_self 1 h₀) hκ hu hl,
  rw [he] at h,
  exact ⟨s,h₀,h₁,ho,hrand,λ A, h.1 _ (λ z, law_guess (A z) (count_pos hk z)),h.2⟩
end

end ds_audit
