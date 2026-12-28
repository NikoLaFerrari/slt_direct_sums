/-
The mode is at least as accurate in expectation as copying the first valid draw.
This calculation also covers a sample containing no valid draws.
-/
import .VotePosition

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
local attribute [-instance] fin.decidable_eq decidable_eq_of_subsingleton
variables {n : ℕ} {Z : Type}

variables [fintype Z] {t : ℝ} {w : Z → ℝ}

local attribute [irreducible] first_valid

lemma copy_step (h : law (marked t w)) (d : ℝ) (n : ℕ) :
   avg (samples (marked t w)) (λ x : fin (n+1) → option Z,marked d w (first_valid x)) =
     t * avg (samples (marked t w)) (λ x : fin n → option Z,marked d w (first_valid x))
     + ∑ a,w a^2 :=
begin
  have law_n : law (samples (marked t w) : (fin n → option Z) → ℝ) := sample_law h,
  rw [split_avg (marked t w) (λ x : fin (n+1) → option Z,marked d w (first_valid x))],
  rw [marked_avg],
  simp only [first_some,with_name,first_none,avg_const law_n,pow_two]
end

lemma copy_reward (h : law (marked t w)) (d : ℝ) (n : ℕ) :
   avg (samples (marked t w)) (λ x : fin n → option Z,marked d w (first_valid x)) =
     t^n*d+series n t*∑ a,w a^2 :=
begin
  induction n with n ih,
  { have law_0 : law (samples (marked t w) : (fin 0 → option Z) → ℝ) := sample_law h,
    simp only [first_empty,with_none,avg_const law_0,series,range_zero,
      sum_empty,zero_mul,add_zero,one_mul,pow_zero] },
  rw [copy_step h,ih,recurrence,pow_succ],
  have S := series_mul n t,
  have T : t*series n t+1=series n t+t^n := by linarith,
  have J := congr_arg (λ v : ℝ,v * ∑ a,w a^2) T, dsimp only at J,
  linarith only [J]
end

theorem first_estimate [nonempty (fin n)] (h : law (marked t w)) (d : ℝ) :
    t^n*d+series n t*∑ a,w a^2 ≤ income (fin n) t d w :=
begin
  rw [←copy_reward h],
  exact @dominate_simple (fin n) Z _ _ _ t w (h.1 none) (λ i,h.1 (some i)) d first_valid (λ π x,first_rename π x)
    (λ x,(first_blank x).trans (no_votes x).symm)
end

end mode

end agnostic
end ds_audit
