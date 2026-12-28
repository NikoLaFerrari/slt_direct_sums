/-
One training record and a fresh test on arbitrary discrete laws. Exact
values in this file include a deterministic learner attaining the infimum.
-/
import .DiscreteTheorem
import .AgnosticProduct
import .AgnosticRisk

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve
open symbol

variables {H X Y : Type} {T : H → X → Y} {p : ℝ}

def achieved (T : H → X → Y) (v : ℝ) :=
  value T 1 v ∧ attainable T 1 v

lemma guarantee_iff : attainable T 1 p ↔ ∃ L,guarantee T L p :=
begin
  rw [attainable_eq],
  exact ⟨by rintro ⟨F,h⟩; exact ⟨read_one F,one_out h⟩,
         by rintro ⟨G,h⟩; exact ⟨pack_one G,one_in h⟩⟩
end

lemma lift_optimum (h : optimum T p) : achieved T p :=
begin
  refine ⟨_,guarantee_iff.mpr h.1⟩,
  rw [value_eq,at_one],exact one_value h
end

lemma change_pair (ns : ∃ x,changes T x) : ∃ z,changes (tensor T) z :=
begin
  obtain ⟨x,h,g,e⟩ := ns,
  exact ⟨(x,x),(h,h),(g,h),λ w,e (congr_arg prod.fst w)⟩
end

lemma nonsingleton_value [nonempty H] (ns : ∃ x,changes T x) :
    ∃ v, value T 1 v :=
by rw [value_eq]; exact risk_exists T ns _

theorem single_values (T : H → X → Y) [nonempty H] (ns : ∃ x,changes T x) :
    ((∃ v,value T 1 v ∧ v < 2/7) ↔ regimes T) ∧
    ((¬ ∀ x,identifying T x) → ∀ v, value T 1 v → 1/4 ≤ v) ∧
    ((¬ ∀ x,identifying T x) → regimes T → achieved T (1/4)) ∧
    ((∀ x,identifying T x) → ∀ f : fintype Y, achieved T (alpha (@fintype.card Y f))) ∧
    ((∀ x,identifying T x) → infinite Y → achieved T (1/4)) ∧
    (∀ _f : fintype Y,(∀ x,identifying T x) ↔ ∃ v,value T 1 v ∧ v < 1/4) :=
begin
  obtain ⟨_,small,_,low,exception,finit,inf⟩ := one_sample_risk T ns,
  have lower : (¬ ∀ x,identifying T x) → ∀ v,value T 1 v → 1/4 ≤ v,
  { intros h v e,apply inf_case e,
    intros w hw,obtain ⟨G,hG⟩ := guarantee_iff.mp hw,exact low h G w hG },
  refine ⟨⟨_,_⟩,lower,λ h r,lift_optimum (exception h r),λ h f,lift_optimum (finit h f),
    λ h i,lift_optimum (inf h i),_⟩,
  { rintro ⟨v,e,h⟩,obtain ⟨w,hw,g⟩ := e.2 _ h,
    obtain ⟨G,hG⟩ := guarantee_iff.mp hw,exact small.mp ⟨G,w,hG,g⟩ },
  { intro h,obtain ⟨G,w,hG,hw⟩ := small.mpr h,obtain ⟨v,e⟩ := nonsingleton_value ns,
    exact ⟨v,e,(e.1 _ (guarantee_iff.mpr ⟨G,hG⟩)).trans_lt hw⟩ },
  { intro f,letI := f,split,
    { intro h,obtain ⟨x,a,b,d⟩ := ns,
      haveI : nonempty Y := ⟨T a x⟩,
      have k : 0 < (fintype.card Y : ℝ) := by exact_mod_cast (fintype.card_pos_iff.mpr (⟨T a x⟩ : nonempty Y)),
      exact ⟨_,(lift_optimum (finit h f)).1,below_quarter k⟩ },
    { rintro ⟨v,e,h⟩,by_contra bad, exact h.not_le (lower bad v e) } }
end

end curve
end agnostic
end ds_audit
