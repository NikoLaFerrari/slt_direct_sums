/-
An ordered i.i.d. word as a head and an independent shorter word.
-/
import .VoteCompare
import algebra.big_operators.fin

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
local attribute [-instance] fin.decidable_eq
variables {n : ℕ} {Z : Type}

def push (a : Z) (x : fin n → Z) : fin (n+1) → Z :=
  @fin.cons n (λ i,Z) a x
@[simp] lemma push_zero (a : Z) (x : fin n → Z) : push a x 0 = a := rfl
@[simp] lemma push_succ (a : Z) (x : fin n → Z) (i : fin n) :
  push a x i.succ = x i := fin.cons_succ _ _ _

def glue (n : ℕ) (Z : Type) : Z × (fin n → Z) ≃ (fin (n+1) → Z) :=
{ to_fun := λ u,push u.1 u.2,
  inv_fun := λ z,(z 0,λ i,z i.succ),
  left_inv := λ ⟨z,x⟩, prod.ext rfl (funext (push_succ z x)),
  right_inv := λ z,fin.cons_self_tail z }

lemma cases_word {P : (fin (n+1) → Z) → Prop} (x : fin (n+1) → Z)
    (h : ∀ a y,P (push a y)) : P x :=
by obtain ⟨⟨a,y⟩,rfl⟩ := (glue n Z).surjective x; exact h a y

variables [fintype Z]
lemma push_samples (w : Z → ℝ) (a : Z) (x : fin n → Z) :
    samples w (push a x) = w a * samples w x :=
by unfold samples; rw [fin.prod_univ_succ]; simp

lemma split_word {A : Type} [add_comm_monoid A] (f : (fin (n+1) → Z) → A) :
    (∑ x,f x) = ∑ a,∑ x,f (push a x) :=
begin
  rw [←equiv.sum_comp (glue n Z) f, ←univ_product_univ,sum_product], refl
end

lemma split_avg (w : Z → ℝ) (f : (fin (n+1) → Z) → ℝ) :
    avg (samples w) f = avg w (λ a,avg (samples w) (λ x,f (push a x))) :=
begin
  unfold avg,
  rw [split_word], simp_rw [push_samples,mul_assoc,mul_sum]
end

end mode

end agnostic
end ds_audit
