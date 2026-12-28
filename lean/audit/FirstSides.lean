/-
Cheap rows, including ties. These lemmas use only the orientations
of the columns actually selected at each observation.
-/
import .FirstSlots

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace one
open uniform

variables {Z J I : Type} [fintype Z] [fintype J] [fintype I]
variables {p : Z → ℝ} {U V : Z → Prop} {R : Z → Z → Prop} {t : ℝ}

def cheap (p : Z → ℝ) (R : Z → Z → Prop) (t : ℝ) (z : Z) := wt p (R z)<2*t

lemma cover (hp : ∀ z,0 ≤ p z) (B : Z → Prop)
    (h : ∀ z,U z → V z ∨ B z) : wt p U ≤ wt p V + wt p B :=
begin
  unfold wt,rw [←sum_add_distrib],refine sum_le_sum (λ z _,_),
  by_cases a : U z,
  { rcases h z a with b|b;simp [a,b];split_ifs;linarith only [hp z] },
  { by_cases b : V z;by_cases c : B z;simp [a,b,c,hp z];linarith only [hp z] }
end

lemma apart (hp : law p) (h : 4*t ≤ 1) {x y : Z}
    (a : cheap p R t x) (b : cheap p R t y) : ∃ w,¬R x w ∧ ¬R y w :=
begin
  by_contra v,
  have g : ∀ w,true → R x w ∨ R y w,
  { intros w _,exact or_iff_not_imp_left.mpr (λ c,by_contra (λ e,v ⟨w,c,e⟩)) },
  have l := cover hp.1 _ g,rw [full hp] at l,
  unfold cheap at a b,linarith only [a,b,h,l]
end

lemma named (hp : law p) (h : 4*t ≤ 1) (cheap_u : ∀ z,U z → cheap p R t z)
    (name : Z → J) (hcol : ∀ z,U z → ∀ u,U u → name z=name u →
      ∀ w,¬R z w → ¬R u w → R z u) :
    wt (credit p R t) U ≤ (fintype.card J:ℝ)*t^2 :=
begin
  refine grouped hp.1 name _,
  intros z a u b e,
  obtain ⟨w,c,d⟩ := apart hp h (cheap_u z a) (cheap_u u b),
  exact hcol z a u b e w c d
end

lemma two_selected (hp : ∀ z,0 ≤ p z) (ht : 0 ≤ t) (U : Z → Prop) {x y : Z}
    (a : cheap p R t x) (b : cheap p R t y) (f : Z → J)
    (h : ∀ z,U z → ¬R x z → ¬R y z → ∀ u,U u → ¬R x u → ¬R y u → f z=f u → R z u) :
    wt (credit p R t) U ≤ ((fintype.card J:ℝ)+8)*t^2 :=
begin
  rw [split _ U (λ z,¬R x z ∧ ¬R y z)],
  have l : wt (credit p R t) (λ z,U z ∧ ¬R x z ∧ ¬R y z) ≤ (fintype.card J:ℝ)*t^2 := grouped hp f (λ z (a : U z ∧ ¬R x z ∧ ¬R y z) u b,
    h z a.1 a.2.1 a.2.2 u b.1 b.2.1 b.2.2),
  let V := λ z,U z ∧ ¬(¬R x z ∧ ¬R y z),
  have aux : wt p V ≤ wt p (R x)+wt p (R y) :=
    cover hp _ (λ z e,or_iff_not_imp_left.mpr (λ c,by_contra (λ d,e.2 ⟨c,d⟩))),
  have k : wt p V ≤ 4*t := by {unfold cheap at a b,linarith only [a,b,aux]},
  have en : wt (credit p R t) V ≤ 2*t*(4*t) :=
    (small hp V R t).trans (mul_le_mul_of_nonneg_left k (by linarith only [ht])),
  exact (add_le_add l en).trans_eq (by ring)
end

end one
end ds_audit
