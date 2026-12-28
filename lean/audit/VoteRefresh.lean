/-
Resampling one coordinate of an independent uniform word does not change its law.
-/
import .VoteCharge

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I Z Y : Type}

def change_at (i : I) (a : Z) (x : I → Z) : I → Z := λ j,if j=i then a else x j

@[simp] lemma here (i : I) (a : Z) (x : I → Z) : change_at i a x i=a :=
by simp [change_at]

lemma away {i j : I} (ne : j≠i) (a : Z) (x : I → Z) : change_at i a x j=x j :=
by simp [change_at,ne]

def rotate (i : I) (v : Z × (I → Z)) : Z × (I → Z) :=
  (v.2 i,change_at i v.1 v.2)

lemma back (i : I) : function.involutive (rotate i : Z × (I → Z) → Z × (I → Z)) :=
begin
  rintro ⟨a,y⟩, apply prod.ext,
  { exact here i a y },
  { change change_at i (y i) (change_at i a y) = y, funext j,
    by_cases h : j=i; simp [change_at,h] }
end

def joined (p : Z → ℝ) (q : Y → ℝ) (v : Z × Y) := p v.1*q v.2

variables [fintype Z] [fintype I]

lemma join_avg [fintype Y] (p : Z → ℝ) (q : Y → ℝ) (f : Z × Y → ℝ) :
   avg (joined p q) f = avg p (λ a,avg q (λ y,f (a,y))) :=
by unfold avg; rw [←univ_product_univ,sum_product]; simp_rw [joined,mul_assoc,mul_sum]

lemma refresh [nonempty Z] (i : I) (f : (I → Z) → ℝ) :
    avg (flat Z) (λ a,avg (samples (flat Z)) (λ x : I → Z,f (change_at i a x))) =
       avg (samples (flat Z)) f :=
begin
  let r : equiv.perm (Z × (I → Z)) := (@back I Z i).to_perm _,
  let q := joined (flat Z) (samples (flat Z) : (I → Z) → ℝ),
  let g : Z × (I → Z) → ℝ := λ v,f v.2,
  have er : q ∘ r = q := rfl,
  have e := exchange r q g,
  rw [er] at e,
  dsimp only [q] at e, rw [join_avg,join_avg] at e,
  have H : avg (flat Z) (λ a,avg (samples (flat Z)) (λ y,g (a,y))) =
     avg (samples (flat Z)) f := avg_const (flat_law Z) (avg (samples (flat Z)) f),
  exact e.trans H
end

variables [nonempty Z] [nonempty I]

lemma refresh_credit (i : I) (w : Z → ℝ) :
  (∑ a : Z,w a * avg (samples (flat Z))
    (λ x : I → Z,w a-w (modal (change_at i a x)))) =
       len Z * avg (samples (flat Z)) (credit w i) :=
begin
  rw [←refresh i (credit w i),flat_scale],
  refine sum_congr rfl _,
  intros a ha, rw [←avg_scale],
  apply avg_map, intro x,
  rw [credit,here]
end

end mode

end agnostic
end ds_audit
