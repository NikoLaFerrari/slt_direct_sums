/-
Every comparator and every law of the reduced path and square games.
-/
import .TwoCenter
import .TwoLeaf
import .TwoBox

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace duo
open tab

lemma path_works : works ff path_rule (37/200) :=
begin
  rintro ⟨i,j⟩ ok A B C D E hA hB hC hD hE _,
  rw [path_formula],
  cases i; cases j,
  { exact center_bound hA hB hC hD hE },
  { rw [path_swap,show A+B+C+D+E = C+D+A+B+E,by ring],
    exact leaf_bound hC hD hA hB hE },
  { exact leaf_bound hA hB hC hD hE },
  { simp [allowed] at ok, exact ok.elim }
end

lemma box_works : works tt box_rule (199/1000) :=
begin
  rintro ⟨i,j⟩ _ A B C D E hA hB hC hD hE no,
  rw [no rfl,box_formula,add_zero],
  cases i; cases j,
  { exact box_bound hA hB hC hD },
  { rw [box_rotate,show A+B+C+D = D+C+A+B,by ring],
    exact box_bound hD hC hA hB },
  { rw [box_rotate,box_rotate,box_rotate,show A+B+C+D=C+D+B+A,by ring],
    exact box_bound hC hD hB hA },
  { rw [box_rotate,box_rotate,show A+B+C+D=B+A+D+C,by ring],
    exact box_bound hB hA hD hC }
end

end duo

end agnostic
end ds_audit
