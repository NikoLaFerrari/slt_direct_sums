/-
Raw likelihood sums for the six rows on pages 9 and 10 of Agnostic Powers.
In each check the kernel reduces the recurrence to a binary integer.
Explicit bits keep the independent checker from repeatedly unfolding large numerals.
-/
import .WitnessTree

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

lemma binary3 : tree 3 3 1 1 1 =
  pos_num.one.bit0.bit0.bit0.bit0.bit0.bit1.bit0.bit1 := rfl

lemma count3 : bill 3 3 1 1 1 = 261 :=
(bill_tree 3 3 1 1 1).trans (congr_arg (λ k : pos_num,(k : ℝ)) binary3)

lemma binary4 : tree 3 4 1 1 1 =
  pos_num.one.bit0.bit1.bit0.bit1.bit1.bit0.bit0.bit0.bit0.bit1 := rfl

lemma count4 : bill 3 4 1 1 1 = 1377 :=
(bill_tree 3 4 1 1 1).trans (congr_arg (λ k : pos_num,(k : ℝ)) binary4)

lemma binary5 : tree 2 5 1 1 1 =
  pos_num.one.bit1.bit1.bit0.bit1.bit1.bit0.bit1.bit0.bit0.bit0 := rfl

lemma count5 : bill 2 5 1 1 1 = 1896 :=
(bill_tree 2 5 1 1 1).trans (congr_arg (λ k : pos_num,(k : ℝ)) binary5)

lemma binary6 : tree 2 6 1 1 1 =
  pos_num.one.bit1.bit1.bit1.bit1.bit0.bit0.bit0.bit0.bit1.bit0.bit0.bit0 := rfl

lemma count6 : bill 2 6 1 1 1 = 7944 :=
(bill_tree 2 6 1 1 1).trans (congr_arg (λ k : pos_num,(k : ℝ)) binary6)

lemma binary9 : tree 2 9 1 1 1 =
  pos_num.one.bit0.bit0.bit0.bit1.bit0.bit0.bit0.bit0.bit0.bit1.bit1.bit0.bit0.bit1.bit0.bit0.bit0.bit0.bit0 := rfl

lemma count9 : bill 2 9 1 1 1 = 557856 :=
(bill_tree 2 9 1 1 1).trans (congr_arg (λ k : pos_num,(k : ℝ)) binary9)

lemma binary15 : tree 2 15 1 1 1 =
  pos_num.one.bit0.bit0.bit1.bit1.bit0.bit0.bit0.bit1.bit1.bit1.bit0.bit1.bit0.bit1.bit1.bit1.bit1.bit0.bit0.bit0.bit0.bit0.bit1.bit1.bit0.bit0.bit0.bit0.bit0.bit0.bit0 := rfl

lemma count15 : bill 2 15 1 1 1 = 2565587328 :=
(bill_tree 2 15 1 1 1).trans (congr_arg (λ k : pos_num,(k : ℝ)) binary15)

end mode

end agnostic
end ds_audit
