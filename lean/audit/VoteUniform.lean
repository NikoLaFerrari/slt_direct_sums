/-
A uniformly filled word has the shifted law. Hence its expected excess
is bounded by the value of the experiment without blanks.
-/
import .VoteFirst
import .VoteMap

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I Z : Type} [fintype I] [fintype Z]

def flat (Z : Type) [fintype Z] : Z → ℝ := λ _,1/len Z

lemma flat_avg (f : Z → ℝ) :
   avg (flat Z) f = (1/len Z)*∑ a,f a :=
by unfold avg flat; rw [mul_sum]

lemma name_sum (c : ℝ) (Z : Type) [fintype Z] : (∑ _ : Z,c) = len Z*c :=
by rw [sum_const,card_univ,nsmul_eq_mul]; refl

variables [nonempty Z]

lemma flat_law (Z : Type) [fintype Z] [nonempty Z] : law (flat Z) :=
⟨λ z,div_nonneg zero_le_one (len_pos Z).le,
  (name_sum (1/len Z) Z).trans (mul_one_div_cancel (len_pos Z).ne')⟩

lemma flat_scale (f : Z → ℝ) :
    len Z*avg (flat Z) f = ∑ a,f a :=
by rw [flat_avg,←mul_assoc,mul_one_div_cancel (len_pos Z).ne',one_mul]

lemma uniform_words (I Z : Type) [fintype I] [fintype Z] [nonempty Z] :
    law (samples (flat Z) : (I → Z) → ℝ) :=
  sample_law (flat_law Z)

lemma perm_words (π : equiv.perm Z) (f : (I → Z) → ℝ) :
    avg (samples (flat Z)) (λ x : I → Z, f (π ∘ x)) =
     avg (samples (flat Z)) f := word_shift π (flat Z) f

def fill (a : option Z) (b : Z) := a.elim b id

def filled (x : I → option Z) (y : I → Z) (i : I) := fill (x i) (y i)

lemma fill_perm (π : equiv.perm Z) (x : I → option Z) (y : I → Z) :
    filled (turn π x) (π ∘ y) = π ∘ filled x y :=
by funext i; simp only [filled,turn,function.comp_apply]; cases x i; refl

def shifted (t : ℝ) (w : Z → ℝ) : Z → ℝ := λ a,w a+t*(1/len Z)

lemma fill_distribution (t : ℝ) (w : Z → ℝ) :
   combined (marked t w) (flat Z) fill = shifted t w :=
begin
  funext a,
  unfold combined,
  rw [marked_avg],
  change t*avg (flat Z) (spike a) + ∑ b,w b * avg (flat Z) (λ _,spike a b) = _,
  simp_rw [point_weight,avg_const (flat_law Z)],
  rw [show (∑ b,w b*spike a b)=w a,from point_weight w a,add_comm], refl
end

variables {t L : ℝ} {w : Z → ℝ}

lemma shifted_law (h : law (marked t w)) : law (shifted t w) :=
begin
  have E := h.2, rw [fintype.sum_option] at E,
  simp only [with_none,with_name] at E,
  refine ⟨λ a,add_nonneg (h.1 (some a)) (mul_nonneg (h.1 none) ((flat_law Z).1 a)),_⟩,
  unfold shifted, rw [sum_add_distrib,name_sum, mul_left_comm, mul_one_div_cancel (len_pos Z).ne',
    mul_one, add_comm], exact E
end

variables [nonempty I]

def full_mass (I : Type) [fintype I] [nonempty I] (t : ℝ) (w : Z → ℝ) :=
  avg (samples (marked t w)) (λ x : I → option Z,avg (samples (flat Z))
    (λ y, w (modal (filled x y))))

theorem full_bound (h : law (marked t w)) (a : Z) (lim : cap_mode I Z L) :
   w a - full_mass I t w ≤ L :=
begin
  have U := shifted_law h, have V := lim _ U a,
  have hs : law (samples (shifted t w) : (I → Z) → ℝ) := sample_law U,
  have B : full_mass I t w = avg (samples (combined (marked t w) (flat Z) fill))
       (λ z : I → Z,w (modal z)) :=
    combined_samples (marked t w) (flat Z) fill (λ z : I → Z,w (modal z)),
  rw [B,fill_distribution],
  unfold rule_cost at V,
  have K : avg (samples (shifted t w)) (λ x : I → Z, shifted t w (modal x)) =
      avg (samples (shifted t w)) (λ x : I → Z,w (modal x)) + t*(1/len Z) :=
    by change avg _ (λ x : I → Z,w (modal x) + t*(1/len Z)) = _;
       rw [avg_add _ (λ x : I → Z,w (modal x)) (λ x,t*(1/len Z)),avg_const hs],
  rw [K] at V, unfold shifted at V ⊢, linarith only [V]
end

end mode

end agnostic
end ds_audit
