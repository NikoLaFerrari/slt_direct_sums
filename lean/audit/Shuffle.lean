/-
Transfer the finite product theorem from the quotient experiment to the
entire observation, so the resulting rule is deterministic on raw data.
-/
import .Fibers

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace fibers

variables {Z B H Y I : Type} [fintype Z] [fintype B] [fintype Y] [fintype H] [fintype I]
variables {w : H → Z → ℝ} {f : H → Z → Y} {π : Z → B} {s : B → Z}

lemma mean_pull (unif : uniform π s w f) (p : B → Y → ℝ) :
  mean π (λ z, p (π z)) = p :=
begin
  ext b y, unfold mean,
  have hs : (size π b : ℝ) ≠ 0 := (nat.cast_pos.mpr (size_pos unif b)).ne',
  have he : ∀ z : {z // π z = b}, p (π ↑z) y = p b y :=
    λ z, congr_arg (λ a,p a y) z.property,
  simp_rw [he],
  rw [sum_const,card_univ,nsmul_eq_mul],
  exact mul_div_cancel_left _ hs
end

lemma pull_optimal (unif : uniform π s w f) {t : ℝ}
  (ho : optimal (mass π w) (λ h b, f h (s b)) t) : optimal w f t :=
begin
  obtain ⟨p,hp,h⟩ := ho.1,
  refine ⟨⟨λ z,p (π z),λ z,hp _,λ a,_⟩,λ q hq,_⟩,
  { rw [← score_mean unif, mean_pull unif], exact h a },
  { obtain ⟨a,ha⟩ := ho.2 _ (mean_law unif hq),
    rw [score_mean unif] at ha, exact ⟨a,ha⟩ }
end

def columns (π : Z → B) (z : I → Z) : I → B := λ i, π (z i)

lemma card_with {X Y : Type} (x : fintype X) (y : fintype Y) (e : X ≃ Y) :
  @fintype.card X x = @fintype.card Y y := @fintype.card_congr X Y x y e

lemma size_columns (π : Z → B) (b : I → B) :
  size (columns π) b = count_orders (size π) b :=
begin
  let e : {z : I → Z // columns π z = b} ≃ (Π i, {x : Z // π x = b i}) :=
  { to_fun := λ z i, ⟨z.val i,congr_fun z.property i⟩,
    inv_fun := λ z, ⟨λ i,z i,funext (λ i, (z i).property)⟩,
    left_inv := λ z, subtype.ext (funext (λ i, rfl)),
    right_inv := λ z, funext (λ i,subtype.ext rfl) },
  unfold size count_orders,
  rw [← fintype.card_pi],
  exact card_with _ _ e
end

lemma uniform_columns (unif : uniform π s w f) :
  uniform (columns π) (columns s) (independent w : (I → H) → (I → Z) → ℝ) (answer f) :=
begin
  refine ⟨λ b,funext (λ i,unif.right _),λ h z,_,λ h z,funext (λ i,unif.label _ _)⟩,
  exact prod_congr rfl (λ i _, unif.weight (h i) (z i))
end

lemma mass_columns (unif : uniform π s w f) :
  mass (columns π) (independent w : (I → H) → (I → Z) → ℝ) = independent (mass π w) :=
begin
  ext h b, rw [mass_eq (uniform_columns unif), size_columns],
  unfold count_orders independent columns,
  simp_rw [mass_eq unif], rw [nat.cast_prod,prod_mul_distrib]
end

/-- The probability of success of any decoder on the quotient equals the
    probability of success of one deterministic rule on the raw sample.
    This is simultaneous for all targets. -/
lemma implement (unif : uniform π s w f) (D : decoder I Y (size π)) :
  ∃ A : (I → Z) → (I → Y), ∀ h : I → H,
    success w f (λ z, point (A z)) h =
      success (mass π w) (λ a b, f a (s b)) (λ b, guess (D b)) h :=
begin
  obtain ⟨A,hA⟩ := realize (size_columns π) D,
  refine ⟨A,λ h,_⟩,
  have he := score_mean (uniform_columns unif) (λ z, point (A z)) h,
  have hd : mean (columns π) (λ z,point (A z)) = λ b,guess (D b) := funext hA,
  rw [mass_columns unif, hd] at he,
  exact he.symm
end

end fibers

/-- One scalar is simultaneously the randomized one-task success and the
    base of the exact randomized product success. Deterministic product
    success is compared directly, without access to an external seed. -/
def comparison {H Z Y : Type} [fintype H] [fintype Z] [fintype Y] (I : Type) [fintype I]
  (w : H → Z → ℝ) (f : H → Z → Y) (κ : ℝ) (r : ℕ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ optimal w f t ∧
    optimal (independent w : (I → H) → (I → Z) → ℝ) (answer f) (t^(r+1)) ∧
    (∀ A : (I → Z) → (I → Y), ∃ h : I → H,
      1-t^(r+1) ≤ 1-success w f (λ z, point (A z)) h) ∧
    (∃ A : (I → Z) → (I → Y), ∀ h : I → H,
      1-success w f (λ z, point (A z)) h ≤ (1+κ^r)*(1-t^(r+1)))

open fibers
theorem shuffle_product {Z B H Y : Type} [fintype Z] [fintype B] [fintype H] [fintype Y]
  [nonempty H] [nonempty Y] {w : H → Z → ℝ} {f : H → Z → Y} {π : Z → B} {s : B → Z}
  (I : Type) [fintype I] (r : ℕ) (hr : fintype.card I = r + 1)
  (hw : ∀ h, law (w h)) (unif : fibers.uniform π s w f) {κ : ℝ}
  (hκ : ∀ h, ∑ z, w h z / (fibers.size π (π z) : ℝ) = κ) :
  comparison I w f κ r :=
begin
  have hc : ∀ h, ∑ b,mass π w h b / (fibers.size π b : ℝ) = κ :=
    λ h, (reciprocal π w h).trans (hκ h),
  obtain ⟨t,h₀,h₁,ho,_,_,D,hD⟩ := optimal_product I r hr (λ a b, f a (s b))
    (mass_law π hw) (size_pos unif) hc,
  have ht := pull_optimal unif ho,
  have hrand : optimal (independent w : (I → H) → (I → Z) → ℝ)
    (answer f) (t^fintype.card I) := randomized_power hw h₀ ht,
  rw [hr] at hrand,
  obtain ⟨A,hA⟩ := implement unif D,
  refine ⟨t,h₀,h₁,ht,hrand,λ P,_,⟨A,λ h,_⟩⟩,
  { obtain ⟨u,hu⟩ := hrand.2 (λ z,point (P z)) (λ z,law_point (P z)),
    exact ⟨u,sub_le_sub_left hu _⟩ },
  { rw [hA], exact hD h }
end

end ds_audit
