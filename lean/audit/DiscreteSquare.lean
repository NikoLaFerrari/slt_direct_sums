/-
The one-observation square test, including the two attained values for
classes with constant and identifying inputs, on all discrete laws.
-/
import .DiscreteFirst

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve
open symbol

variables {H K X Y U V : Type} {T : H → X → Y} {S : K → U → V} [nonempty H] [nonempty K]

theorem square_values (T : H → X → Y) (ns : ∃ x,changes T x) :
    ((∀ x,identifying T x) ↔ ∃ v, value (tensor T) 1 v ∧ v ≤ 1/4) ∧
    ((¬ ∀ x,identifying T x) → ∀ v, value (tensor T) 1 v → 1/3 ≤ v) ∧
    (tracks T → (¬at_least_three T → achieved (tensor T) (1/3)) ∧
      (at_least_three T → achieved (tensor T) (1/2))) :=
begin
  obtain ⟨classify,other,prices⟩ := one_sample_square T,
  have lower : (¬ ∀ x,identifying T x) → ∀ v, value (tensor T) 1 v → 1/3 ≤ v,
  { intros h v e,apply inf_case e,
    intros w hw,obtain ⟨G,hG⟩ := guarantee_iff.mp hw,exact other h G w hG },
  refine ⟨⟨_,_⟩,lower,λ g,⟨λ s,lift_optimum ((prices g).1 s),λ l,lift_optimum ((prices g).2 l)⟩⟩,
  { intro h,obtain ⟨v,e⟩ := nonsingleton_value (change_pair ns),
    exact ⟨v,e,e.1 _ (guarantee_iff.mpr (classify.mp h))⟩ },
  { rintro ⟨v,e,g⟩,by_contra h,linarith only [lower h v e,g] }
end

lemma three_functions (inj : function.injective S) (many : several K) : at_least_three S :=
begin
  obtain ⟨e⟩ := three_names many,
  have I := inj.comp e.injective,
  exact ⟨e 0,e 1,e 2,λ h,(by dec_trivial : (0:fin 3) ≠ 1) (I h),
    λ h,(by dec_trivial : (1:fin 3) ≠ 2) (I h),λ h,(by dec_trivial : (2:fin 3) ≠ 0) (I h)⟩
end

lemma split_first (inj : function.injective T) (inj' : function.injective S)
    (ns : ∃ x,changes T x) (all : ∀ x,identifying T x) (bad : ¬∀ z,identifying S z)
    (eq : same_value T S 1 ∧ same_value T S 2) :
    achieved T (1/4) ∧ achieved S (1/4) ∧
      achieved (tensor T) (1/4) ∧ achieved (tensor S) (1/2) :=
begin
  simp_rw [same_value_eq] at eq,
  obtain ⟨i,t,_,many,_⟩ :=
    (first_two_agree T S inj inj' ns all bad).1.mp ((two_events T S).mp eq),
  letI := i,
  have u := single_values T ns,
  have v := single_values S t.2.2,
  have w := single_values (tensor T) (change_pair ns),
  exact ⟨u.2.2.2.2.1 all i,v.2.2.1 bad (or.inl t.1),
      w.2.2.2.2.1 (identifies_product all) (by apply_instance),
      ((square_values S t.2.2).2.2 t).2 (three_functions inj' many)⟩
end

end curve
end agnostic
end ds_audit
