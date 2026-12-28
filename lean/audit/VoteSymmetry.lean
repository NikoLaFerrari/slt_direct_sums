/-
The output of an equivariant mode on a uniform word is uniform.
Averaging a squared difference over permutations gives a triangle inequality.
-/
import .VoteUniform

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I Z : Type} [fintype I] [nonempty I] [fintype Z] [nonempty Z]

lemma constant_law {p : Z → ℝ} (h : law p) (e : ∀ a b,p a=p b) : p = flat Z :=
begin
  funext a,
  apply eq_div_of_mul_eq (len_pos Z).ne',
  rw [mul_comm,←name_sum,←h.2],
  exact sum_congr rfl (λ b _,e a b)
end

lemma mode_uniform (I Z : Type) [fintype I] [nonempty I] [fintype Z] [nonempty Z] :
    induced (samples (flat Z)) (modal : (I → Z) → Z) = flat Z :=
begin
  apply constant_law (induced_law (uniform_words I Z) modal),
  intros a b, let π := equiv.swap a b,
  unfold induced,
  rw [←perm_words π (λ x : I → Z,spike b (modal x))],
  refine avg_map _ _ (λ x,_),
  dsimp only, rw [modal_rename π.injective x],
  have e : π a = b := equiv.swap_apply_left a b,
  unfold spike, rw [←e, π.injective.eq_iff]
end

lemma mode_moment (I : Type) [fintype I] [nonempty I] (w : Z → ℝ) :
   avg (samples (flat Z)) (λ y : I → Z,w (modal y)) = avg (flat Z) w :=
by rw [convert_mean (samples (flat Z)) modal w,mode_uniform]

def cross (w : Z → ℝ) (a b : Z) :=
  avg (flat (equiv.perm Z)) (λ π,w (π a)*w (π b))

lemma cross_perm (w : Z → ℝ) (π : equiv.perm Z) (a b : Z) :
   cross w (π a) (π b) = cross w a b :=
  exchange (shuffle π) (flat (equiv.perm Z)) (λ σ,w (σ a)*w (σ b))

lemma cross_same (w : Z → ℝ) (a b : Z) :
   cross w b b = cross w a a :=
by simpa only [equiv.swap_apply_left] using cross_perm w (equiv.swap a b) a a

lemma cross_comm (w : Z → ℝ) (a b : Z) :
   cross w b a = cross w a b :=
avg_map _ _ (λ π,mul_comm _ _)

lemma cross_top (w : Z → ℝ) (a b : Z) :
   cross w a b ≤ cross w a a :=
begin
  have E : 2*cross w a b ≤ cross w a a+cross w b b,
  { unfold cross, rw [←avg_scale,←avg_add],
    exact avg_le (flat_law _) (λ π,by linarith only [sq_nonneg (w (π a)-w (π b))]) },
  rw [cross_same w a b] at E, linarith only [E]
end

lemma cross_triangle (w : Z → ℝ) (a b c : Z) :
   cross w a c + cross w b c ≤ cross w a a + cross w a b :=
begin
  by_cases e : a=c, { subst c, rw [cross_comm w a b] },
  by_cases g : a=b,
  { subst b, exact add_le_add (cross_top w a c) (cross_top w a c) },
  have h := cross_perm w (equiv.swap b c) a b,
  rw [equiv.swap_apply_of_ne_of_ne g e, equiv.swap_apply_left] at h,
  rw [h,add_comm,←cross_same w a b],
  exact add_le_add_right (cross_top w b c) _
end

end mode

end agnostic
end ds_audit
