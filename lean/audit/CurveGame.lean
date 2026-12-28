/-
Q3. A single experiment for every sample size. A finitely supported law is
specified by an arbitrary finite index type and a map into input-label pairs.
Weights are real, zero weights and repeated records are allowed.
-/
import .WitnessTheorem
import .SymbolTheorem

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve

open sparse
local attribute [-instance] fin.decidable_eq decidable_eq_of_subsingleton

abbreviation rule (X Y : Type) (n : ℕ) := (fin n → X × Y) → X → Y

variables {X Y H I : Type} [fintype I] {n : ℕ} {p : I → ℝ} {T : H → X → Y}

def accuracy (p : I → ℝ) (z : I → X × Y) (f : X → Y) :=
  avg p (λ i,reward f (z i))

def learned (p : I → ℝ) (z : I → X × Y) (F : rule X Y n) :=
  avg (samples p) (λ x : fin n → I,accuracy p z (F (z ∘ x)))

/-- The order of quantifiers allows improper learners. The rule must work
simultaneously against every law and every comparison function. -/
def bound (T : H → X → Y) (F : rule X Y n) (L : ℝ) : Prop :=
  ∀ (J : Type) (f : fintype J) (p : J → ℝ) (z : J → X × Y), @law J f p → ∀ h,
    @accuracy X Y J f p z (T h)-@learned X Y J f n p z F ≤ L

def feasible (T : H → X → Y) (n : ℕ) (L : ℝ) := ∃ F : rule X Y n,bound T F L

def risk (T : H → X → Y) (n : ℕ) := symbol.infimum (feasible T n)

lemma accuracy_range (hp : law p) (z : I → X × Y) (f : X → Y) :
  0 ≤ accuracy p z f ∧ accuracy p z f ≤ 1 :=
begin
  have E : ∀ i, 0 ≤ reward f (z i) ∧ reward f (z i) ≤ 1,
  { intro i, unfold reward hit, split_ifs; norm_num },
  exact ⟨(avg_const hp 0).symm.le.trans (avg_le hp (λ i,(E i).1)),
    (avg_le hp (λ i,(E i).2)).trans (avg_const hp 1).le⟩
end

lemma learned_range (hp : law p) (z : I → X × Y) (F : rule X Y n) :
  0 ≤ learned p z F ∧ learned p z F ≤ 1 :=
begin
  have H : law (samples p : (fin n → I) → ℝ) := sample_law hp,
  exact ⟨(avg_const H 0).symm.le.trans
      (avg_le H (λ x,(accuracy_range hp z (F (z ∘ x))).1)),
    (avg_le H (λ x,(accuracy_range hp z (F (z ∘ x))).2)).trans (avg_const H 1).le⟩
end

lemma risk_exists (T : H → X → Y) [nonempty H] (ns : ∃ x,changes T x) (n : ℕ) :
   ∃ v,risk T n v :=
begin
  obtain ⟨x,a,b,d⟩ := ns,
  let s : set ℝ := {L | feasible T n L},
  have ne : s.nonempty,
  { refine ⟨1,λ _,T a,_⟩,
    intros J f u z h t, letI := f,
    exact (sub_le_self _ (learned_range h z _).1).trans (accuracy_range h z _).2 },
  have low : bdd_below s,
  { refine ⟨-1,_⟩, rintro L ⟨F,u⟩,
    let z : unit → X × Y := λ _,obs T a x,
    have E := u unit (by apply_instance) (mode.flat unit) z (mode.flat_law unit) a,
    linarith only [E,(accuracy_range (mode.flat_law unit) z (T a)).1,
      (learned_range (mode.flat_law unit) z F).2] },
  refine ⟨Inf s,(λ L h,cInf_le low h),_⟩,
  intros b e, obtain ⟨L,h,t⟩ := exists_lt_of_cInf_lt ne e, exact ⟨L,h,t⟩
end

end curve

end agnostic
end ds_audit
