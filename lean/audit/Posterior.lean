/-
Bayes certificate for simultaneous success in a finite experiment.
The test label is an arbitrary function of target and observation.
The maximizing single rule may depend on the weights; no learner
in the product needs to split its observations into separate tasks.
-/
import .Columns
noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit

variables {Z Y H I : Type} [fintype Z] [fintype Y] [fintype H] [fintype I]

def score (w : H → Z → ℝ) (f : H → Z → Y) (p : Z → Y → ℝ) (h : H) : ℝ :=
  ∑ z, w h z * p z (f h z)

lemma score_range {w : H → Z → ℝ} (f : H → Z → Y) {p : Z → Y → ℝ}
  (hw : ∀ h, law (w h)) (hp : ∀ z, law (p z)) (h : H) :
  0 ≤ score w f p h ∧ score w f p h ≤ 1 :=
begin
  split,
  { exact sum_nonneg (λ z _, mul_nonneg ((hw h).1 z) ((hp z).1 _)) },
  { refine le_trans (sum_le_sum (λ z _, _)) (le_of_eq (hw h).2),
    exact mul_le_of_le_one_right ((hw h).1 z) ((hp z).le_one _) }
end

def joint (π : H → ℝ) (w : H → Z → ℝ) (f : H → Z → Y) (z : Z) (y : Y) : ℝ :=
  ∑ h, if f h z = y then π h * w h z else 0

lemma joint_nn {π : H → ℝ} {w : H → Z → ℝ} (f : H → Z → Y)
  (hπ : law π) (hw : ∀ h, law (w h)) (z : Z) (y : Y) :
  0 ≤ joint π w f z y :=
begin
  apply sum_nonneg, intros h hh, split_ifs,
  { exact mul_nonneg (hπ.1 h) ((hw h).1 z) },
  { exact le_rfl }
end

lemma average (π : H → ℝ) (w : H → Z → ℝ) (f : H → Z → Y) (p : Z → Y → ℝ) :
  (∑ h, π h * score w f p h) = ∑ z, ∑ y, joint π w f z y * p z y :=
begin
  unfold score joint,
  simp_rw [mul_sum, sum_mul],
  rw [sum_comm],
  refine sum_congr rfl (λ z _, _), conv_rhs { rw [sum_comm] },
  refine sum_congr rfl (λ h _, _),
  rw [sum_eq_single (f h z)],
  { simp [mul_assoc] },
  { intros y _ hy, simp [ne.symm hy] },
  { simp }
end

lemma joint_product (π : H → ℝ) (w : H → Z → ℝ) (f : H → Z → Y)
  (z : I → Z) (y : I → Y) :
  joint (λ h : I → H, ∏ i, π (h i)) (independent w) (answer f) z y =
    ∏ i, joint π w f (z i) (y i) :=
begin
  unfold joint independent,
  rw [← separate (λ i h, if f h (z i) = y i then π h * w h (z i) else 0)],
  refine sum_congr rfl (λ h _, _),
  split_ifs with e,
  { rw [← prod_mul_distrib], apply prod_congr rfl,
    intros i hi,
    have hi' : f (h i) (z i) = y i := congr_fun e i,
    simp [hi'] },
  { symmetry,
    have hn : ∃ i, f (h i) (z i) ≠ y i,
    { by_contra v, exact e (funext (λ i, by_contradiction (λ u, v ⟨i,u⟩))) },
    obtain ⟨i,hi⟩ := hn,
    exact prod_eq_zero (mem_univ i) (by simp [hi]) }
end

lemma bayes_product {π : H → ℝ} {w : H → Z → ℝ} (f : H → Z → Y)
  (hπ : law π) (hw : ∀ h, law (w h))
  {Q : (I → Z) → (I → Y) → ℝ} (hQ : ∀ z, law (Q z))
  {c : Z → ℝ} (hc : ∀ z y, joint π w f z y ≤ c z) :
  (∑ h : I → H, (∏ i, π (h i)) * success w f Q h) ≤ (∑ z, c z)^fintype.card I :=
begin
  let W : (I → H) → ℝ := λ h, ∏ i, π (h i),
  change (∑ h : I → H, W h * score (independent w) (answer f) Q h) ≤ _,
  rw [average],
  calc
    (∑ z, ∑ y, joint W (independent w) (answer f) z y * Q z y) ≤ ∑ z : I → Z, ∏ i, c (z i) : begin
      refine sum_le_sum (λ z _, _),
      let a := ∏ i, c (z i),
      calc
        (∑ y, joint W (independent w) (answer f) z y * Q z y) ≤ ∑ y, a * Q z y : begin
          refine sum_le_sum (λ y _, mul_le_mul_of_nonneg_right _ ((hQ z).1 y)),
          dsimp only [W], rw [joint_product],
          exact prod_le_prod (λ i _, joint_nn f hπ hw _ _) (λ i _, hc _ _)
        end
        ... = a : by rw [← mul_sum,(hQ z).2,mul_one]
    end
    ... = (∑ z, c z)^fintype.card I : by simpa only [prod_const,card_univ] using separate (λ i : I,c)
end

def point (y₀ : Y) (y : Y) : ℝ := if y = y₀ then 1 else 0

lemma law_point (y₀ : Y) : law (point y₀) :=
begin
  split,
  { intro y, unfold point, split_ifs; norm_num },
  { rw [sum_eq_single y₀],
    { simp [point] },
    { intros y _ hy, simp [point,hy] },
    { simp } }
end

lemma law.below {p a : H → ℝ} (hp : law p) {b : ℝ}
  (hub : (∑ h, p h * a h) ≤ b) : ∃ h, a h ≤ b :=
begin
  by_contra hn,
  have hh : ∀ h, b < a h := λ h, lt_of_not_ge (λ v, hn ⟨h,v⟩),
  obtain ⟨h₀,h₁⟩ := hp.witness,
  apply not_lt_of_ge hub,
  calc
    b = ∑ h, p h * b : by rw [←sum_mul, hp.2,one_mul]
    ... < ∑ h, p h * a h : sum_lt_sum (λ h _, mul_le_mul_of_nonneg_left (hh h).le (hp.1 _))
       ⟨h₀, mem_univ _, mul_lt_mul_of_pos_left (hh h₀) h₁⟩
end

/-- A one-column prior with this envelope bounds every joint rule. -/
theorem finite_prior {π : H → ℝ} {w : H → Z → ℝ} (f : H → Z → Y)
  (hπ : law π) (hw : ∀ h, law (w h))
  {Q : (I → Z) → (I → Y) → ℝ} (hQ : ∀ z, law (Q z))
  {c : Z → ℝ} (hc : ∀ z y, joint π w f z y ≤ c z) :
  ∃ h : I → H, success w f Q h ≤ (∑ z, c z)^fintype.card I :=
(law.prod (λ i : I, hπ)).below (bayes_product f hπ hw hQ hc)

lemma weighted_best [nonempty Y] (π : H → ℝ) (w : H → Z → ℝ) (f : H → Z → Y) :
  ∃ p : Z → Y → ℝ, (∀ z, law (p z)) ∧ ∃ c : Z → ℝ,
    (∀ z y, joint π w f z y ≤ c z) ∧ (∑ h, π h * score w f p h) = ∑ z, c z :=
begin
  choose b hb using (λ z, exists_max_image univ (joint π w f z) univ_nonempty),
  refine ⟨λ z, point (b z),λ z,law_point _,λ z,joint π w f z (b z),
    λ z y, (hb z).2 y (mem_univ _),_⟩,
  rw [average],
  apply sum_congr rfl,
  intros z hz,
  rw [sum_eq_single (b z)],
  { simp [point] },
  { intros y _ hy, simp [point,hy] },
  { simp }
end

end ds_audit
