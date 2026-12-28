/-
Paired likelihoods for a word of names and blanks.
-/
import .Vote

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I Z : Type} [fintype I]

def marked (t : ℝ) (w : Z → ℝ) (a : option Z) := a.elim t w
@[simp] lemma with_name (t : ℝ) (w : Z → ℝ) (a : Z) :
  marked t w (some a) = w a := rfl
@[simp] lemma with_none (t : ℝ) (w : Z → ℝ) :
  marked t w none = t := rfl

lemma marked_nn {t : ℝ} {w : Z → ℝ} (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i) :
    ∀ a,0 ≤ marked t w a :=
by intro a; cases a; [exact ht,exact hw _]

lemma marked_law [fintype Z] {t : ℝ} {w : Z → ℝ} (ht : 0 ≤ t) (hw : ∀ i,0 ≤ w i)
    (e : ∑ i,w i = 1-t) : law (marked t w) :=
⟨marked_nn ht hw,by simp [fintype.sum_option,e]⟩

variables [fintype Z]

lemma rename_word (t : ℝ) (w : Z → ℝ) (x : I → option Z) (π : equiv.perm Z) :
   samples (marked t w) (turn π x) = samples (marked t (w ∘ π)) x :=
begin
  refine prod_congr rfl _,
  intros i hi, unfold turn, cases x i; refl
end

lemma full_word (t : ℝ) (w : Z → ℝ) (x : I → Z) :
   samples (marked t w) (λ i,some (x i)) = samples w x := rfl

def residue (t : ℝ) (w : Z → ℝ) (x : I → option Z) (a b : Z) :=
  ∏ i, if x i=some a then 1 else if x i=some b then 1 else marked t w (x i)

lemma likelihood (t : ℝ) (w : Z → ℝ) (x : I → option Z) {a b : Z} (h : a≠b) :
    samples (marked t w) x =
      (w a)^votes x a*(w b)^votes x b*residue t w x a b :=
begin
  have E : ∀ j, (w j)^votes x j =
      ∏ i, if x i=some j then w j else 1,
  { intro j, rw [←prod_filter (λ i,x i=some j) (λ _,w j)], exact (prod_const (w j)).symm },
  rw [E,E], unfold residue samples,
  rw [←prod_mul_distrib,←prod_mul_distrib],
  apply prod_congr rfl,
  intros i hi,
  by_cases ea : x i=some a, { simp [ea,h] },
  by_cases eb : x i=some b, { simp [eb,ne.symm h] },
  simp [ea,eb]
end

lemma residue_swap (t : ℝ) (w : Z → ℝ) (x : I → option Z) (a b : Z) :
    residue t (w ∘ equiv.swap a b) x a b = residue t w x a b :=
begin
  apply prod_congr rfl, intros i hi,
  cases x i with z, { simp },
  by_cases l : z=a, { simp [l] },
  by_cases r : z=b, { simp [r] },
  simp [l,r,equiv.swap_apply_of_ne_of_ne l r]
end

lemma ordered_pow {u v : ℝ} (hu : 0≤u) (hv : 0≤v) {A B : ℕ} (h : B≤A) :
    0 ≤ (u-v)*(u^A*v^B - v^A*u^B) :=
begin
  obtain ⟨k,e⟩ := nat.exists_eq_add_of_le h,
  rw [e,pow_add,pow_add,
    show (u-v)*(u^B*u^k*v^B-v^B*v^k*u^B) =
      (u^B*v^B)*((u-v)*(u^k-v^k)), by ring],
  refine mul_nonneg (mul_nonneg (pow_nonneg hu _) (pow_nonneg hv _)) _,
  rcases le_total u v with a|a,
  { exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a)
      (sub_nonpos.mpr (pow_le_pow_of_le_left hu a _)) },
  { exact mul_nonneg (sub_nonneg.mpr a)
      (sub_nonneg.mpr (pow_le_pow_of_le_left hv a _)) }
end

lemma compare_swap {t : ℝ} {w : Z → ℝ} (ht : 0 ≤ t) (hw : ∀ i,0 ≤ w i)
    (x : I → option Z) (a b : Z) (h : votes x b ≤ votes x a) :
    0 ≤ (w a-w b)*(samples (marked t w) x -
            samples (marked t (w ∘ equiv.swap a b)) x) :=
begin
  by_cases e : a=b, { simp [e] },
  have g : 0 ≤ residue t w x a b,
  { unfold residue, apply prod_nonneg,
    intros i hi, split_ifs; try {exact zero_le_one}, exact marked_nn ht hw _ },
  have y := mul_nonneg (ordered_pow (hw a) (hw b) h) g,
  rw [likelihood t w x e,likelihood t (w ∘ equiv.swap a b) x e,residue_swap],
  simp only [function.comp_apply,equiv.swap_apply_left,equiv.swap_apply_right],
  linarith only [y]
end

def shuffle (σ : equiv.perm Z) : equiv.perm (equiv.perm Z) :=
{ to_fun := λ π, σ.trans π, inv_fun := λ π,σ.symm.trans π,
  left_inv := by intro π; ext i; simp,
  right_inv := by intro π; ext i; simp }

lemma vote_margin {t : ℝ} {w : Z → ℝ} (ht : 0 ≤ t) (hw : ∀ i,0 ≤ w i)
    (x : I → option Z) (a b : Z) (h : votes x b ≤ votes x a) :
    0 ≤ ∑ π : equiv.perm Z, samples (marked t (w ∘ π)) x * (w (π a)-w (π b)) :=
begin
  let F : equiv.perm Z → ℝ := λ π, samples (marked t (w ∘ π)) x * (w (π a)-w (π b)),
  let σ := shuffle (equiv.swap a b),
  have step : ∀ π,0 ≤ F π+F (σ π),
  { intro π,
    have z := compare_swap ht (show ∀ i,0 ≤ (w ∘ π) i,from λ i,hw _) x a b h,
    have ea : σ π a = π b := congr_arg π (equiv.swap_apply_left a b),
    have eb : σ π b = π a := congr_arg π (equiv.swap_apply_right a b),
    dsimp only [F], rw [ea,eb],
    change 0 ≤ (w (π a)-w (π b))*(samples (marked t (w ∘ π)) x-
      samples (marked t (w ∘ σ π)) x) at z,
    linarith only [z] },
  have g : 0 ≤ ∑ π, (F π+F (σ π)) := sum_nonneg (λ π _,step π),
  rw [sum_add_distrib,equiv.sum_comp σ F] at g,
  change 0 ≤ ∑ π,F π, linarith only [g]
end

end mode

end agnostic
end ds_audit
