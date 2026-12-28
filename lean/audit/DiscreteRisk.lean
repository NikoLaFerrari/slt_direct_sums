/-
The first slot of an i.i.d. word is the independent test. The rule only sees
the records in the remaining slots. Compare the signed gain with each concept.
-/
import .DiscreteSum

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve

open sparse
local attribute [-instance] fin.decidable_eq decidable_eq_of_subsingleton

variables {X Y H I : Type} {n : ℕ} {p : I → ℝ}

def diff (z : I → X × Y) (F : rule X Y n) (f : X → Y) (x : fin (n+1) → I) :=
   reward f (z (x 0)) - reward (F (λ i,z (x i.succ))) (z (x 0))

def excess (p : I → ℝ) (z : I → X × Y) (F : rule X Y n) (f : X → Y) :=
   ∑' x : fin (n+1) → I,weight p x * diff z F f x

def on_discrete (T : H → X → Y) (F : rule X Y n) (L : ℝ) : Prop :=
  ∀ (I : Type) (p : I → ℝ) (z : I → X × Y), discrete p → ∀ h,
     excess p z F (T h) ≤ L

lemma sum_reward {d : ℕ} (hp : discrete p)
    (f : (fin d → I) → X → Y) (z : (fin d → I) → X × Y) :
   summable (λ x,weight p x * reward (f x) (z x)) :=
begin
  refine @dominated I p d hp (λ x,weight p x * reward (f x) (z x)) _ _,
  { intro x, exact mul_nonneg (weight_nn hp x) (nat.cast_nonneg _) },
  { intro x, exact mul_le_of_le_one_right (weight_nn hp x)
     (by unfold reward; exact_mod_cast hit_le _ _) }
end

lemma sum_excess (hp : discrete p) (z : I → X × Y) (F : rule X Y n) (f : X → Y) :
   summable (λ x : fin (n+1) → I,weight p x * diff z F f x) :=
begin
  have B := sum_reward hp (λ _ : fin (n+1) → I,f) (λ x,z (x 0)),
  have C := sum_reward hp (λ x : fin (n+1) → I,F (λ i,z (x i.succ))) (λ x,z (x 0)),
  simp only [diff,mul_sub], exact B.sub C
end

lemma finite_average [fintype I] (hp : law p) (z : I → X × Y) (F : rule X Y n) (f : X → Y) :
   ∑ x : fin (n+1) → I,weight p x * diff z F f x = accuracy p z f - learned p z F :=
begin
  change avg (samples p) (diff z F f) = _,
  rw [mode.split_avg p (diff z F f)],
  have E : ∀ i (x : fin n → I),diff z F f (mode.push i x) =
     reward f (z i) - reward (F (z ∘ x)) (z i) :=
    by intros i x; unfold diff; simp only [mode.push_zero,mode.push_succ,function.comp],
  have g : law (samples p : (fin n → I) → ℝ) := sample_law hp,
  simp_rw [E,avg_sub,avg_const g],
  rw [mode.avg_commute p (samples p) (λ i x,reward (F (z ∘ x)) (z i))], refl
end

end curve

end agnostic
end ds_audit
