/-
The one-observation square game. For a fixed comparator a,b,c denote
correct observations of the first, second or both names. The value o indicates
which singleton determines both names under the binary rule, if either.
-/
import .AgnosticLower

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

open tab

def active (m : tab) := m = a ∨ m = b ∨ m = c

def covers (o : option bool) (t u : tab) : Prop :=
  u=fixed ∨ (active u ∧
   (t=c ∨ (t=a ∧ (u=a ∨ o=some tt)) ∨ (t=b ∧ (u=b ∨ o=some ff))))

def lower_bit (o : option bool) (t u : tab) : ℝ := if covers o t u then 1 else 0
def comparator (t : tab) : ℝ := if t=fixed ∨ active t then 1 else 0
def bound : option bool → ℝ
| none := 1/2
| (some _) := 1/3

def charge (o : option bool) (M f A B C : ℝ) :=
  M*f + A*(if o=some tt then A+B+C else A)
      + B*(if o=some ff then A+B+C else B) + C*(A+B+C)

lemma score_comparator (s : list Z) (q : Z → ℝ) (r : Z → tab) :
  wt s q (λ z,comparator (r z)) =
    freq s q r fixed + freq s q r a + freq s q r b + freq s q r c :=
by rw [by_tag s q r comparator]; simp [comparator,active]

lemma lower_value (s : list Z) (q : Z → ℝ) (r : Z → tab) (o : option bool) :
  wt s q (λ z, wt s q (λ u,lower_bit o (r z) (r u))) =
    charge o (mass s q) (freq s q r fixed) (freq s q r a) (freq s q r b) (freq s q r c) :=
begin
  rw [by_tag s q r (λ t,wt s q (λ u,lower_bit o t (r u))),mass_by_tag s q r],
  have ev : ∀ t, wt s q (λ u,lower_bit o t (r u)) =
    freq s q r fixed*lower_bit o t fixed + freq s q r miss*lower_bit o t miss +
    freq s q r a*lower_bit o t a + freq s q r b*lower_bit o t b +
    freq s q r c*lower_bit o t c + freq s q r d*lower_bit o t d :=
    λ t, by_tag s q r (lower_bit o t),
  simp_rw [ev],
  rcases o with _|(_|_); simp [lower_bit,covers,active,charge]; ring
end

lemma charge_bound (o : option bool) (M f A B C : ℝ) :
  M*(f+A+B+C)-charge o M f A B C ≤ bound o * M^2 :=
begin
  rcases o with _|(_|_); simp [charge,bound,←one_div],
  { linarith only [sq_nonneg (M-(A+B+C)),sq_nonneg (A-B),sq_nonneg C] },
  { linarith only [sq_nonneg (2*M-3*(A+B+C)),sq_nonneg (2*A-(A+B+C))] },
  { linarith only [sq_nonneg (2*M-3*(A+B+C)),sq_nonneg (2*B-(A+B+C))] }
end

theorem upper_game (s : list Z) (q : Z → ℝ) (r : Z → tab) (o : option bool) :
  mass s q * wt s q (λ z,comparator (r z)) -
    wt s q (λ z, wt s q (λ u,lower_bit o (r z) (r u))) ≤ bound o * (mass s q)^2 :=
by rw [score_comparator,lower_value]; exact charge_bound _ _ _ _ _ _

end agnostic
end ds_audit
