/-
The first and second ordered product laws and the corresponding expected rewards.
-/
import .CurveWeights

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve

open sparse
local attribute [-instance] fin.decidable_eq decidable_eq_of_subsingleton

variables {X Y I A : Type} [fintype I] {p : I → ℝ}

def pair (a b : A) := mode.push a (λ _ : fin 1,b)

@[simp] lemma pair_left (a b : A) : pair a b 0=a := rfl
@[simp] lemma pair_right (a b : A) : pair a b 1=b := mode.push_succ a (λ _ : fin 1,b) 0

lemma pair_lift (z : I → A) (a b : I) :
  z ∘ pair a b = pair (z a) (z b) :=
begin
  apply funext, rw [fin.forall_fin_succ], split,
  { refl },
  { intro i, simp [pair] }
end

lemma draw_one (hp : law p) (f : (fin 1 → I) → ℝ) :
   avg (samples p) f = avg p (λ i,f (λ _,i)) :=
begin
  rw [←single_avg hp (0 : fin 1) (λ i,f (λ _,i))],
  refine mode.avg_map _ _ _,
  intro x, exact congr_arg f (funext (λ i,congr_arg x (subsingleton.elim i (0 : fin 1))))
end

lemma draw_two (hp : law p) (f : (fin 2 → I) → ℝ) :
   avg (samples p) f = avg p (λ i,avg p (λ j,f (pair i j))) :=
begin
  rw [mode.split_avg p f], apply mode.avg_map,
  intro i, exact draw_one hp (λ y,f (mode.push i y))
end

def read_one (F : rule X Y 1) (z : X × Y) := F (λ _,z)
def read_two (F : rule X Y 2) (z v : X × Y) := F (pair z v)

lemma outcome_one (hp : law p) (z : I → X × Y) (F : rule X Y 1) :
   learned p z F = avg p (λ i,accuracy p z (read_one F (z i))) :=
  draw_one hp (λ x : fin 1 → I,accuracy p z (F (z ∘ x)))

lemma outcome_two (hp : law p) (z : I → X × Y) (F : rule X Y 2) :
   learned p z F = avg p (λ i,avg p (λ j,accuracy p z (read_two F (z i) (z j)))) :=
by unfold learned; rw [draw_two hp]; simp_rw [pair_lift]; refl

def pack_one (L : X × Y → X → Y) : rule X Y 1 := λ x,L (x 0)
def pack_two (L : duo.learner X Y) : rule X Y 2 := λ x,L (x 0) (x 1)

lemma exact_one (L : X × Y → X → Y) : read_one (pack_one L)=L := rfl
lemma exact_two (L : duo.learner X Y) : read_two (pack_two L)=L :=
by funext a b; simp [read_two,pack_two]

end curve

end agnostic
end ds_audit
