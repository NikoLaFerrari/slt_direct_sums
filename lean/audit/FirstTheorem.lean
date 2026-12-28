/-
Q2, exact first sample for the finite nested classes in Three Labels.
No optimization oracle or limiting laws. Each maximum is attained.
-/
import .FirstPack

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace one
open uniform

variables {J I B K : Type} [fintype J] [fintype I] [fintype B] [fintype K]

/-- Every law on all inputs and all three labels satisfies these bounds,
    and one finite law attains the upper bound for both nested classes.
    The ordering of comparison indices is arbitrary. -/
theorem nested [nonempty I] [nonempty B] [nonempty K]
    (r : bool × B → ℕ) (ord : function.injective r)
    (ej : 8 ≤ fintype.card J) (ei : 4 ≤ fintype.card I)
    (size : fintype.card K+12 ≤ fintype.card B) :
    (∀ p : obs J I B K → ℝ,law p →
       first_value p original ≤ 1 - 1/slots J I ∧
       first_value p (smaller r) ≤ first_value p (larger r) ∧
       first_value p (larger r) ≤ 1 - 1/cap_total J I B) ∧
    (∃ p : obs J I B K → ℝ,law p ∧ first_value p original = 1 - 1/slots J I) ∧
    (∃ p : obs J I B K → ℝ,law p ∧
       first_value p (smaller r) = 1 - 1/cap_total J I B ∧
       first_value p (larger r) = 1 - 1/cap_total J I B) :=
begin
  have h : ∀ p : obs J I B K → ℝ,law p →
       first_value p original ≤ 1 - 1/slots J I ∧
       first_value p (smaller r) ≤ first_value p (larger r) ∧
       first_value p (larger r) ≤ 1 - 1/cap_total J I B :=
    λ p hp,⟨upper_core hp ej ei query,
      subfamily hp _ _ (λ j,⟨add_h j,λ z,iff.rfl⟩),value_upper r ej ei size hp⟩,
  refine ⟨h,_,_⟩,
  { obtain ⟨p,hp,l⟩ := (@core_example J I B K _ _ _ _ _ ej ei),
    exact ⟨p,hp,le_antisymm (h p hp).1 l⟩ },
  { obtain ⟨p,hp,l⟩ := (@small_example J I B K _ _ _ _ _ ej ei r),
    obtain ⟨m,u⟩ := (h p hp).2,
    exact ⟨p,hp,le_antisymm (m.trans u) l,le_antisymm u (l.trans m)⟩ }
end

end one
end ds_audit
