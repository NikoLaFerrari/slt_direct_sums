/-
Two training observations, one independent test. Finite laws may have arbitrary real weights.
-/
import .AgnosticClassification

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace duo
open tab

abbreviation policy := tab → tab → bits

def digit (i : bool) : ℝ := ((if i then 1 else 0 : ℕ):ℝ)
@[simp] lemma digit_zero : digit ff = 0 := by simp [digit]
@[simp] lemma digit_one : digit tt = 1 := by simp [digit]
lemma digit_options (i : bool) : digit i = 0 ∨ digit i = 1 := by cases i; simp
lemma digit_nn (i : bool) : 0 ≤ digit i := by cases i; simp
lemma digit_le (i : bool) : digit i ≤ 1 := by cases i; simp
@[simp] lemma digit_flip (i : bool) : digit (bnot i) = 1-digit i :=
by cases i; simp

def value (A B C D : ℝ) (t : bits) :=
  A+C+(B-A)*digit t.1+(D-C)*digit t.2

lemma agree (u A B C D : ℝ) (t : bits) :
  direct u A B C D t = u + value A B C D t :=
begin
  rcases t with ⟨i,j⟩,
  cases i; cases j; simp [value,direct]; ring
end

def mix (A B C D E : ℝ) (f : tab → ℝ) := A*f a+B*f b+C*f c+D*f d+E*f miss

/-- Two ordered training draws. E is the total mass of blanks.
Constant inputs have the same test reward for every table prediction. -/
def regret (W : policy) (t : bits) (A B C D E : ℝ) :=
  (A+B+C+D+E)^2 * value A B C D t -
  mix A B C D E (λ z, mix A B C D E (λ w, value A B C D (W z w)))

abbreviation learner (X Y : Type) := X × Y → X × Y → X → Y

def guarantee2 (T : H → X → Y) (F : learner X Y) (v : ℝ) : Prop :=
  ∀ (I : Type) (z : I → X × Y) (s : list I) (q : I → ℝ), (∀ i, 0 ≤ q i) → ∀ h,
    (mass s q)^2 * wt s q (λ k, reward (T h) (z k)) -
    wt s q (λ i, wt s q (λ j, wt s q (λ k,reward (F (z i) (z j)) (z k)))) ≤
    v*(mass s q)^3

def allowed (sq : bool) (t : bits) := t ≠ (tt,tt) ∨ sq = tt
def safe (sq : bool) (W : policy) (v : ℝ) : Prop :=
   ∀ t, allowed sq t → ∀ A B C D : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ D →
    regret W t A B C D 0 ≤ v * (A+B+C+D)^3

def works (sq : bool) (W : policy) (v : ℝ) : Prop :=
   ∀ t, allowed sq t → ∀ A B C D E : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ D → 0 ≤ E →
    (sq=tt → E=0) → regret W t A B C D E ≤ v * (A+B+C+D+E)^3

def bounded (T : H → X → Y) (low high : ℝ) : Prop :=
  (∀ F v, guarantee2 T F v → low ≤ v) ∧ (∃ F, guarantee2 T F high)

end duo

end agnostic
end ds_audit
