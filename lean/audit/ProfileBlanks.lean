/-
Using two names throughout, the excess cost of dropping blanks for n at
least three is at most 2/27. This already suffices for the sharp distance
when the one-sample square value is also reported.
-/
import .DiscreteSquare

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve
open symbol

open sparse
local attribute [-instance] fin.decidable_eq decidable_eq_of_subsingleton

variables {X Y H Z : Type} {T : H → X → Y}
variables {L t : ℝ} {w : bool → ℝ} {n : ℕ} [nonempty (fin n)]

lemma binary_cost (hn : 3≤n) (h : law (mode.marked t w))
    (lim : mode.cap_mode (fin n) bool L) (a b : bool) :
    mode.regret n t (w b) w a ≤ L+2/27 :=
begin
  obtain ⟨c,lo,hi,z,g⟩ := mode.second_risk hn h lim (w b) a,
  have hs := mode.mean_total h,
  simp [len] at hs,
  have hw : 0 ≤ w b := h.1 (some b),
  have ht : 0 ≤ t := h.1 none,
  have hu := mode.marked_at_most h,
  have hv : 0 ≤ mode.variance w := sum_nonneg (λ _ _,sq_nonneg _),
  have pos : 0 ≤ (n:ℝ)*c*mode.variance w :=
    mul_nonneg (mul_nonneg (nat.cast_nonneg _) (by linarith only [lo])) hv,
  refine g.trans (add_le_add_left _ _),
  have e : t*(mode.mean w-w b)-n*c*mode.variance w ≤ t*((1-t)/2) :=
    (sub_le_self _ pos).trans (mul_le_mul_of_nonneg_left (by linarith only [hw,hs]) ht),
  refine (mul_le_mul_of_nonneg_left e (pow_nonneg ht (n-1))).trans _,
  rw [←mul_assoc,←pow_succ',nat.sub_add_cancel (by omega : 1≤n)],
  have h2 := pow_le_pow_of_le_one ht hu (show 2≤n,by omega),
  refine (mul_le_mul_of_nonneg_right h2 (by linarith only [hu] : 0≤(1-t)/2)).trans _,
  rw [←sub_nonneg],
  rw [show 2/27-t^2*((1-t)/2)=(t-2/3)^2*(t+1/3)/2,by ring],
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [ht])) (by norm_num)
end

theorem ignore_invalid (hn : 3≤n) (S : bool → X → Y) (inj : function.injective S)
    (id : ∀ x,changes S x → identifying S x)
    (lim : mode.cap_mode (fin n) bool L) :
    feasible S n (L+2/27) :=
begin
  refine ⟨follow S n ff,_⟩,intros I f p z hp a, letI := f,
  let r := λ i,symbol.index S (z i),
  let e := function.embedding.refl bool,
  have hr : codes e S z r,
  { intro i,change r i = option.map e (r i), cases r i;refl },
  have g : law (mode.marked (empty_mass p r) (named p r)) :=
    by rw [←name_law]; exact mode.induced_law hp r,
  exact (coded_excess inj id hr hp a ff).trans_le (binary_cost hn g lim a ff)
end

end curve
end agnostic
end ds_audit
