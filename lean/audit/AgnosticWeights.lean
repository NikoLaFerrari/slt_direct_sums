/-
Q3: finite weighted laws. Unnormalized weights allow the empirical lists directly.
-/
import .AgnosticBoundary
import data.real.basic
import algebra.big_operators.ring
import tactic.ring
import tactic.simp_rw

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

def wt (s : list Z) (q f : Z → ℝ) : ℝ := (s.map (λ z,q z*f z)).sum
def mass (s : list Z) (q : Z → ℝ) := wt s q (λ _, 1)

lemma wt_cons (x : Z) (s : list Z) (q f : Z → ℝ) :
  wt (x::s) q f = q x*f x + wt s q f := by simp [wt]
lemma wt_nil (q f : Z → ℝ) : wt [] q f = 0 := rfl
lemma wt_const (s : list Z) (q : Z → ℝ) (v : ℝ) :
  wt s q (λ _, v) = mass s q*v :=
begin
  unfold mass, induction s with z s ih,
  { simp [wt_nil] },
  { rw [wt_cons,wt_cons,ih,mul_one,add_mul] }
end
lemma wt_le {q f g : Z → ℝ} (s : list Z) (hq : ∀ z,0 ≤ q z) (h : ∀ z, f z ≤ g z) :
  wt s q f ≤ wt s q g :=
by induction s with x s ih; [exact le_refl _, {rw [wt_cons,wt_cons], exact add_le_add (mul_le_mul_of_nonneg_left (h x) (hq x)) ih}]
lemma wt_nn {q f : Z → ℝ} (s : list Z) (hq : ∀ z,0 ≤ q z) (hf : ∀ z, 0 ≤ f z) :
  0 ≤ wt s q f :=
by induction s with x s ih; [exact le_refl _,{rw [wt_cons], exact add_nonneg (mul_nonneg (hq x) (hf x)) ih}]
lemma wt_add (s : list Z) (q f g : Z → ℝ) :
  wt s q (λ z, f z+g z) = wt s q f+wt s q g :=
by induction s with x s ih; [simp [wt_nil],simp only [wt_cons,ih]]; ring
lemma wt_scale (s : list Z) (q : Z → ℝ) (c : ℝ) (f : Z → ℝ) :
  wt s q (λ z, c*f z) = c*wt s q f :=
by induction s with x s ih; [simp [wt_nil],simp only [wt_cons,ih]]; ring

def reward (f : X → Y) (z : X × Y) := (hit f z : ℝ)
def quarter (T : H → X → Y) (L : X × Y → X → Y) : Prop :=
  ∀ (s : list (X × Y)) (q : X × Y → ℝ), (∀ z, 0 ≤ q z) → ∀ h,
   4*(mass s q * wt s q (reward (T h))) ≤
   (mass s q)^2 + 4*wt s q (λ z,wt s q (reward (L z)))

lemma unit_mass (s : list Z) : mass s (λ _,1) = (s.length:ℝ) :=
begin
  unfold mass, induction s with x s ih,
  { simp [wt_nil] },
  { rw [wt_cons,ih], simp, ring }
end

lemma unit_success (s : list (X × Y)) (f : X → Y) :
  wt s (λ _,1) (reward f) = (count f s:ℝ) :=
begin
  unfold count, induction s with x s ih,
  { simp [wt_nil] },
  { rw [wt_cons,ih,one_mul], simp [reward] }
end
lemma unit_learner (s : list (X × Y)) :
  wt s (λ _,1) (λ z,wt s (λ _,1) (reward (L z))) = (pairs L s:ℝ) :=
begin
  simp_rw [unit_success], unfold pairs,
  have hs : ∀ r : list (X × Y),
    wt r (λ _,1) (λ z,(count (L z) s:ℝ)) = ((r.map (λ z,count (L z) s)).sum:ℝ),
  { intro r, induction r with z r ih,
    { simp [wt_nil] },
    { rw [wt_cons,ih,one_mul], simp } },
  exact hs s
end

lemma quarter_below (hL : quarter T L) : below T L :=
begin
  intros s hs h,
  have he := hL s (λ _,1) (λ _, zero_le_one) h,
  rw [unit_mass,unit_success,unit_learner] at he,
  have hf : 4*(s.length*count (T h) s) ≤ s.length^2+4*pairs L s := by exact_mod_cast he,
  have hh : 0 < s.length := list.length_pos_of_ne_nil hs,
  linarith only [hf,nat.mul_pos hh hh]
end
end agnostic
end ds_audit
