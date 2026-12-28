/-
Theorem 2 of Agnostic Powers for discrete laws, including infinitely many
nonzero atoms. All sample sizes use the same definition of expected excess.
-/
import .DiscreteScale
import .CurveTheorem

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve

open symbol
local attribute [-instance] fin.decidable_eq decidable_eq_of_subsingleton

variables {X Y H K U V : Type} {T : H → X → Y} {n : ℕ} {L : ℝ} {F : rule X Y n}

theorem discrete_iff : on_discrete T F L ↔ bound T F L :=
begin
  split,
  { intros h I f p z hp a, letI := f,
    have E : discrete p := ⟨hp.1,by rw [←hp.2]; exact has_sum_fintype p⟩,
    have g := h I p z E a,
    unfold excess at g,
    rw [tsum_fintype,finite_average hp] at g, exact g },
  { intros h I p z hp a,
    exact pass_limit hp (sum_excess hp z F (T a)) (bounded_box h hp z a) }
end

def attainable (T : H → X → Y) (n : ℕ) (L : ℝ) :=
  ∃ F : rule X Y n,on_discrete T F L

def value (T : H → X → Y) (n : ℕ) := infimum (attainable T n)

def same_value (T : H → X → Y) (S : K → U → V) (n : ℕ) :=
   ∃ v, value T n v ∧ value S n v

def same_curve (T : H → X → Y) (S : K → U → V) :=
   ∀ n : ℕ,1≤n → same_value T S n

lemma attainable_eq (T : H → X → Y) (n : ℕ) : attainable T n = feasible T n :=
by funext u; apply propext; unfold attainable feasible; exact exists_congr (λ _,discrete_iff)

lemma value_eq (T : H → X → Y) (n : ℕ) : value T n = risk T n :=
by unfold value risk; rw [attainable_eq]

lemma same_value_eq [nonempty H] [nonempty K] (T : H → X → Y) (S : K → U → V) (n : ℕ) :
   same_value T S n = agree T S n :=
by unfold same_value agree; rw [value_eq,value_eq]

lemma same_curve_eq [nonempty H] [nonempty K] (T : H → X → Y) (S : K → U → V) :
    same_curve T S = whole T S :=
by unfold same_curve whole; simp_rw [same_value_eq]

/-- Every law on a countable discrete record space is included. Each function
has one index. On arbitrary types the size condition groups all infinite
classes together. In the countable setting an identifying coordinate makes
an infinite class countably infinite. -/
theorem discrete_classification (T : H → X → Y) (S : K → U → V) [nonempty H] [nonempty K]
    (inj : function.injective T) (inj' : function.injective S)
    (ns : ∃ x,changes T x) (all : ∀ x,identifying T x) (bad : ¬∀ z,identifying S z) :
    (same_curve T S ↔ same_value T S 1 ∧ same_value T S 2) ∧
    ((same_value T S 1 ∧ same_value T S 2) ↔
       infinite Y ∧ tracks S ∧ several H ∧ several K ∧ same_size H K) ∧
    (same_curve T S →
      value T 1 (1/4) ∧ value S 1 (1/4) ∧
      (∃ w,symbol_value H w ∧ value T 2 w ∧ value S 2 w) ∧
      ∀ n : ℕ,3≤n → attainable T n = attainable S n ∧
        ∀ h : nonempty (fin n), attainable T n = @alphabet_bound H n h) :=
begin
  simp_rw [same_curve_eq,same_value_eq,value_eq,attainable_eq],
  exact classify T S inj inj' ns all bad
end

end curve

end agnostic
end ds_audit
