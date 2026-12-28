/-
Q3, the exact finite alphabet upper bound when each input separates all distinct concepts.
-/
import .AgnosticLower
import algebra.big_operators.order
import tactic.choose

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

variables [fintype Y]

/-- At each input bijectively rename *all* labels, using the same name
for a concept everywhere, even when some symbols are never used. -/
lemma label_names [nonempty H] (id : ∀ x, identifying T x) (x₀ x : X) :
  ∃ g : Y ≃ Y, ∀ h, g (T h x) = T h x₀ :=
begin
  let s := set.range (λ h, T h x),
  let f : Y → Y := λ y, follow T (x,y) x₀,
  have hf : ∀ h, f (T h x) = T h x₀,
  { intro h, dsimp [f], rw [@follow_target X Y H T _ (x,T h x) h (id x) rfl] },
  have inj : set.inj_on f s,
  { rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij,
    dsimp at hij ⊢, rw [hf,hf] at hij, rw [id x₀ _ _ hij] },
  have m : set.maps_to f s (finset.univ : finset Y) :=
    λ _ _, finset.mem_univ _,
  obtain ⟨g,hg⟩ := set.maps_to.exists_equiv_extend_of_card_eq rfl m inj,
  let c : (finset.univ : finset Y) ≃ Y :=
    ⟨subtype.val,λ y,⟨y,finset.mem_univ _⟩,λ a,by cases a;refl,λ y,rfl⟩,
  exact ⟨g.trans c, λ h,(hg _ ⟨h,rfl⟩).trans (hf h)⟩
end

def colored (g : X → Y ≃ Y) (j : Y) (z : X × Y) : ℝ := if j = g z.1 z.2 then 1 else 0
def palette (g : X → Y ≃ Y) (s : list (X × Y)) (q : X × Y → ℝ) (j : Y) :=
  wt s q (colored g j)
def copy_name (g : X → Y ≃ Y) (z : X × Y) (x : X) := (g x).symm (g z.1 z.2)

lemma paint (g : X → Y ≃ Y) (j : Y) (f : X → Y) (hf : ∀ x, g x (f x) = j) :
  reward f = colored g j :=
begin
  funext z, unfold reward hit colored,
  rw [←hf z.1, (g z.1).injective.eq_iff], split_ifs; simp
end

lemma palette_eval (g : X → Y ≃ Y) (s : list (X × Y)) (q : X × Y → ℝ) (p : Y → ℝ) :
  wt s q (λ z,p (g z.1 z.2)) = ∑ j,p j*palette g s q j :=
begin
  induction s with z s ih,
  { simp [wt_nil,palette] },
  { rw [wt_cons,ih], unfold palette,
    simp_rw [wt_cons,mul_add], rw [finset.sum_add_distrib],
    apply congr_arg (λ v,v+∑ j,p j*wt s q (colored g j)), simp [colored,mul_ite,finset.sum_ite_eq' finset.univ (g z.1 z.2) (λ j,q z*p j),mul_comm] }
end

lemma palette_mass (g : X → Y ≃ Y) (s : list (X × Y)) (q : X × Y → ℝ) :
  ∑ j,palette g s q j = mass s q :=
by simpa [mass] using (palette_eval g s q (λ _, 1)).symm

lemma palette_copy (g : X → Y ≃ Y) (s : list (X × Y)) (q : X × Y → ℝ) :
  wt s q (λ z,wt s q (reward (copy_name g z))) = ∑ j,(palette g s q j)^2 :=
begin
  have E : ∀ z, reward (copy_name g z) = colored g (g z.1 z.2) :=
    λ z, paint g _ _ (λ x,(g x).apply_symm_apply _),
  simp_rw [E,sq],
  exact palette_eval g s q (palette g s q)
end

/-- Completing the square at the biased uniform distribution, without
dividing by the number of unchosen symbols. -/
lemma palette_bound (p : Y → ℝ) (M : ℝ) (a : Y) (hp : ∑ j,p j = M) :
    M*p a - ∑ j,(p j)^2 ≤ alpha (fintype.card Y) * M^2 :=
begin
  let k := (fintype.card Y:ℝ),
  have pos : 0 < k := by exact_mod_cast fintype.card_pos_iff.mpr ⟨a⟩,
  let f : Y → ℝ := λ j, 4*k^2*(p j)^2 - 4*k*M*p j + M^2 +
    if j = a then (-4*k^2*M*p a + k*(k+2)*M^2) else 0,
  have lower : 0 ≤ ∑ j, f j,
  { apply finset.sum_nonneg,
    intros j hj, dsimp [f], split_ifs with e,
    { subst j, linarith only [sq_nonneg (2*k*p a-M-k*M)] },
    { linarith only [sq_nonneg (2*k*p j-M)] } },
  dsimp only [f] at lower,
  rw [finset.sum_add_distrib,finset.sum_add_distrib,finset.sum_sub_distrib,
      ←finset.mul_sum,←finset.mul_sum,hp,finset.sum_const, nsmul_eq_mul] at lower,
  simp only [finset.sum_ite_eq' finset.univ a (λ _, -4*k^2*M*p a + k*(k+2)*M^2),
    finset.mem_univ,if_true,finset.card_univ] at lower,
  change 4*k^2*∑ j,(p j)^2 - 4*k*M*M + k*M^2 + (-4*k^2*M*p a + k*(k+2)*M^2) ≥ 0 at lower,
  change M*p a - ∑ j, (p j)^2 ≤ (k-1)/(4*k) * M^2,
  rw [div_mul_eq_mul_div,le_div_iff (by linarith : 0 < 4*k)],
  apply le_of_mul_le_mul_left _ pos, linarith only [lower]
end

theorem finite_upper [nonempty H] (id : ∀ x, identifying T x) (x₀ : X) :
    ∃ L, guarantee T L (alpha (fintype.card Y)) :=
begin
  choose g hg using label_names id x₀,
  refine ⟨copy_name g,_⟩,
  intros s q hq h,
  rw [palette_copy,paint g (T h x₀) (T h) (λ x,hg x h)],
  exact palette_bound _ _ _ (palette_mass g s q)
end

end agnostic
end ds_audit
