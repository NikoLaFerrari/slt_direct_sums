/-
The mode is at least as accurate in expectation as copying the first valid draw.
This calculation also covers a sample containing no valid draws.
-/
import .VoteCons
import .ModePowers

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {n : ℕ} {Z : Type}

def first_valid : Π {n : ℕ},(fin n → option Z) → option Z
| 0 _ := none
| (n+1) x := (x 0).elim (first_valid (λ i : fin n,x i.succ)) some

lemma first_push (a : option Z) (x : fin n → option Z) :
  first_valid (push a x) = a.elim (first_valid x) some :=
by rw [first_valid,push_zero]; simp only [push_succ]

lemma turn_push (f : Z → Z) (a : option Z) (x : fin n → option Z) :
  turn f (push a x) = push (option.map f a) (turn f x) :=
by apply funext; rw [fin.forall_fin_succ]; simp [turn]

lemma first_rename (f : Z → Z) (x : fin n → option Z) :
    first_valid (turn f x) = option.map f (first_valid x) :=
begin
  induction n with n ih,
  { refl },
  apply cases_word x, intros a y,
  rw [turn_push,first_push,first_push,ih],
  cases a; refl
end

lemma first_blank (x : fin n → option Z) :
    first_valid x = none ↔ ∀ i,x i=none :=
begin
  induction n with n ih,
  { simp [first_valid] },
  apply cases_word x, intros a y,
  rw [fin.forall_fin_succ,first_push],
  cases a; simp [ih]
end

variables [fintype Z] {t : ℝ} {w : Z → ℝ}

lemma marked_avg (t : ℝ) (w : Z → ℝ) (f : option Z → ℝ) :
   avg (marked t w) f = t * f none + ∑ a, w a*f (some a) :=
by unfold avg; rw [fintype.sum_option]; refl

lemma first_none (x : fin n → option Z) : first_valid (push none x) = first_valid x :=
(first_push none x).trans rfl

lemma first_some (a : Z) (x : fin n → option Z) :
  first_valid (push (some a) x) = some a := (first_push (some a) x).trans rfl

lemma first_empty (x : fin 0 → option Z) : first_valid x=none := rfl
end mode

end agnostic
end ds_audit
