/-
The prior gives the full lower bound on any finite set of names, including subsets of an infinite set.
-/
import .SymbolPrior

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace symbol
open duo

variables [fintype Z] [nonempty Z] {F : learner X Y} {v : ℝ}

lemma turn (f : Z → Z → Z → ℝ) :
   ∑ h,∑ i,∑ j, f h i j = ∑ i,∑ j,∑ h, f h i j :=
by rw [finset.sum_comm]; exact finset.sum_congr rfl (λ i _,finset.sum_comm)
lemma first_total (h : Z) :
  ∑ i, ∑ j, tilt h i * (tilt h j * tilt h i) = 2*n Z*((n Z)^2 + 3*n Z) :=
begin
  rw [← second h,finset.mul_sum],
  apply finset.sum_congr rfl, intros i _,
  rw [← finset.mul_sum, ← finset.sum_mul,total], ring
end
lemma posterior_total (x : X) (label : Z → Y) (inj : function.injective label)
    (f : Z → Z → X → Y) :
  (∑ h,∑ i,∑ j, tilt h i * (tilt h j * benefit x label h (f i j))) ≤
        n Z * (2*n Z*((n Z)^2+3*n Z)) :=
begin
  have E : ∑ h : Z,∑ i,∑ j, tilt h i * (tilt h j * tilt h i) =
      n Z * (2*n Z*((n Z)^2+3*n Z)),
  { simp_rw [first_total], simp [n,fintype.card] },
  rw [← E,turn (λ h i j:Z,tilt h i * (tilt h j * benefit x label h (f i j))),
    turn (λ h i j:Z, tilt h i * (tilt h j * tilt h i))],
  exact finset.sum_le_sum (λ i _,finset.sum_le_sum (λ j _,posterior x label inj i j _))
end
lemma expand_sum (q f : Z → ℝ) :
  wt finset.univ.to_list q f = ∑ i,q i * f i :=
by simp [wt,finset.sum_to_list]

lemma law_lower (gu : guarantee2 T F v) (x : X) (t : Z → H)
    (inj : function.injective (λ i,T (t i) x)) :
  alpha (n Z) ≤ v :=
begin
  let label := λ i,T (t i) x,
  let z : Z → X × Y := λ i,(x,label i),
  let f := λ i j,F (z i) (z j),
  let L := (2*n Z)^2*(1+n Z)-v*(2*n Z)^3,
  have lower : ∀ h : Z,L ≤ ∑ i,∑ j,tilt h i * (tilt h j * benefit x label h (f i j)),
  { intro h, have g := gu Z z finset.univ.to_list _ (tnonneg h) (t h),
    have tm : mass finset.univ.to_list (tilt h) = 2*n Z :=
      by unfold mass; rw [expand_sum]; simpa using total h,
    have win : wt finset.univ.to_list (tilt h) (λ i,reward (T (t h)) (z i)) = 1+n Z,
    { rw [expand_sum], exact (named x label inj h h (T (t h)) rfl).trans (ttop h) },
    have pair : ∀ i j, wt finset.univ.to_list (tilt h)
        (λ k,reward (F (z i) (z j)) (z k)) = benefit x label h (f i j) :=
      λ i j,expand_sum _ _,
    rw [win,tm] at g,
    simp_rw [pair,expand_sum] at g,
    dsimp only [L],
    rw [sub_le_comm],
    simp_rw [← finset.mul_sum],
    exact g },
  have A := le_trans (finset.sum_le_sum (λ h (_: h ∈ finset.univ),lower h))
    (posterior_total x label inj f),
  have tr : ∑ _h : Z,L = n Z * L := by simp [L,n,fintype.card]; ring,
  rw [tr] at A,
  have hn := npos Z,
  have B := le_of_mul_le_mul_left A hn,
  dsimp only [L] at B, unfold alpha,
  rw [div_le_iff (by linarith : 0 < 4*n Z)],
  apply le_of_mul_le_mul_left _ (pow_pos hn 2),
  linarith only [B]
end

end symbol

end agnostic
end ds_audit
