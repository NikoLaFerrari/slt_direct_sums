/-
The first agnostic value of a direct square separates the two power rates.
Both constants in the second regime are exact for the classes B_m.
-/
import .AgnosticExtend

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

/-- Every input identifies the concept iff the square has a deterministic
one-draw guarantee of 1/4. The other regime costs at least 1/3.
If all inputs are constant or identifying and both kinds occur, the
exact value is 1/3 for two concepts, 1/2 for three or more concepts. -/
theorem one_sample_square (T : H → X → Y) [nonempty H] :
    ((∀ x, identifying T x) ↔ ∃ L, guarantee (tensor T) L (1/4)) ∧
    ((¬ ∀ x, identifying T x) → ∀ L v, guarantee (tensor T) L v → 1/3 ≤ v) ∧
    (tracks T → (¬at_least_three T → optimum (tensor T) (1/3)) ∧
      (at_least_three T → optimum (tensor T) (1/2))) :=
begin
  obtain ⟨classify,lower⟩ := square_test T,
  refine ⟨classify,lower,_⟩, intro ht,
  exact ⟨λ small,⟨third_upper ht small,lower (not_all ht)⟩,
         λ three,⟨half_upper ht,three_lower ht three⟩⟩
end

end agnostic
end ds_audit
