/-
Deterministic minimax values as lower bounds with arbitrarily good upper guarantees. No attainment hypothesis is needed to compare two tasks.
-/
import .SymbolBinary
import .SymbolBounds

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace symbol
open duo

/-- The nonempty set of feasible error bounds has infimum x. -/
def infimum (P : ℝ → Prop) (x : ℝ) : Prop :=
  (∀ w, P w → x ≤ w) ∧ (∀ b, x < b → ∃ w,P w ∧ w < b)

def first_risk (T : H → X → Y) := infimum (λ w,∃ L,guarantee T L w)
def next_risk (T : H → X → Y) := infimum (λ w,∃ F,guarantee2 T F w)

lemma inf_case {P : ℝ → Prop} {x y : ℝ}
   (e : infimum P x) (l : ∀ w,P w → y ≤ w) : y ≤ x :=
begin
  by_contra v,
  obtain ⟨w,p,g⟩ := e.2 y (lt_of_not_ge v),
  exact (l w p).not_lt g
end
lemma unique {P : ℝ → Prop} {x y : ℝ} (e : infimum P x) (u : infimum P y) :
    x=y := le_antisymm (inf_case u e.1) (inf_case e u.1)
lemma one_value {w : ℝ} (a : optimum T w) : first_risk T w :=
begin
  refine ⟨_,λ b h,⟨w,a.1,h⟩⟩, rintro d ⟨L,hL⟩, exact a.2 L d hL
end
lemma two_value {w : ℝ} (a : bounded T w w) : next_risk T w :=
begin
  refine ⟨_,λ b h,⟨w,a.2,h⟩⟩, rintro d ⟨F,hF⟩, exact a.1 F d hF
end
lemma inside {lo hi w : ℝ} (g : next_risk T w) (a : bounded T lo hi) :
   lo ≤ w ∧ w ≤ hi :=
⟨inf_case g (by rintro d ⟨F,hF⟩; exact a.1 F d hF), g.1 hi a.2⟩

lemma all_change (ns : ∃ x,changes T x) (id : ∀ z,identifying T z) :
   ∀ z,changes T z :=
begin
  obtain ⟨x,i,j,e⟩ := ns,
  exact λ z,⟨i,j,λ a,e (congr_fun (id z i j a) x)⟩
end

lemma two_names [fintype H] (ns : ∃ x, changes T x) : 2 ≤ fintype.card H :=
begin
  obtain ⟨x,i,j,hij⟩ := ns, by_contra e,
  have sm : fintype.card H ≤ 1 := by linarith,
  exact hij (by rw [fintype.card_le_one_iff.mp sm i j])
end

/-- At least three concepts whenever the indexing type is finite. -/
def several (H : Type) := ∀ f : fintype H, 3 ≤ @fintype.card H f
def standard (T : H → X → Y) : Prop :=
  (∀ f : fintype H, bounded T (alpha (@fintype.card H f)) (alpha (@fintype.card H f))) ∧
  (infinite H → bounded T (1/4) (1/4))

variables [nonempty H]

lemma observe_symbol (inj : function.injective T) (id : ∀ x, changes T x → identifying T x)
    (ns : ∃ x, changes T x) (either : several H ∨ ∀ x,identifying T x) :
    standard T :=
begin
  obtain ⟨x,hx⟩ := ns,
  split,
  { intro f, letI := f,
    refine ⟨λ F w gu,finite_symbols gu x inj (id x hx),_⟩,
    by_cases sm : fintype.card H=2,
    { have all := either.resolve_left (λ g, by linarith only [g f,sm]),
      have E : alpha (fintype.card H)=1/8 := by rw [sm]; norm_num [alpha],
      change ∃ F,guarantee2 T F (alpha (fintype.card H)),
      rw [E], exact binary_upper inj all (all_change ⟨x,hx⟩ all) sm },
    { have lo : 2 ≤ fintype.card H := two_names (show ∃ u,changes T u,from ⟨x,hx⟩),
      have three : 3 ≤ fintype.card H := lt_of_le_of_ne lo (ne.symm sm),
      refine many_upper inj id _, unfold n, exact_mod_cast three } },
  { intro h, letI := h,
    exact ⟨λ F v gu,infinite_symbols gu x inj (id x hx),quarter_two id⟩ }
end

lemma constant_two (inj : function.injective T) (ht : tracks T) (few : ¬several H) :
   bounded T (4/27) (4/27) :=
begin
  obtain ⟨f,sm⟩ := not_forall.mp few,
  letI := f,
  have h : 2 ≤ fintype.card H := two_names ht.2.2,
  exact ⟨λ F w gu,fixed_lower ht gu,fixed_upper inj ht.1 (by linarith)⟩
end

end symbol

end agnostic
end ds_audit
