/-
Ordinary records ask one binary question in a slot. An external record
has one common bit on all words. Only the displayed records can
distinguish any two words in one specified order.
-/
import .FirstSides
import data.fintype.prod
import data.fintype.sum
import data.fintype.option

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace one
open uniform

variables {Z J I : Type} [fintype Z] [fintype J] [fintype I]
variables {p : Z → ℝ} {U V : Z → Prop} {R : Z → Z → Prop} {t : ℝ}

abbreviation record (J I : Type) := (J × I × bool) ⊕ bool

def ans (a : J → I) : record J I → Prop
| (sum.inl (j,i,tt)) := a j = i
| (sum.inl (j,i,ff)) := a j ≠ i
| (sum.inr b) := b = tt

def key (j₀ : J) : record J I → J × bool
| (sum.inl (j,i,b)) := (j,b)
| (sum.inr b) := (j₀,b)

lemma local_ans (j₀ : J) (a b : J → I) (x : record J I)
    (e : a (key j₀ x).1 = b (key j₀ x).1) : ans a x ↔ ans b x :=
begin
  rcases x with ⟨j,i,_|_⟩|u,
  { change a j=b j at e,simp [ans,e] },
  { change a j=b j at e,simp [ans,e] },
  { exact iff.rfl }
end

def distinct (a b : J → I) : J × bool → record J I
| (j,tt) := sum.inl (j,a j,tt)
| (j,ff) := sum.inl (j,b j,ff)

lemma unique_row (j₀ : J) {a b : J → I} {x : record J I}
    (l : ans a x) (r : ¬ans b x) : x = distinct a b (key j₀ x) :=
begin
  rcases x with ⟨j,i,_|_⟩|u,
  { have h : b j=i := not_not.mp r, rw [← h], refl },
  { change a j=i at l,rw [←l],refl },
  { exact (r l).elim }
end

def word_rows (R : Z → Z → Prop) (U : Z → Prop) (d : Z → record J I) (w : Z → J → I) :=
   ∀ z,U z → ∀ u,R z u ↔ (ans (w z) (d u) ↔ ans (w z) (d z))

lemma opposite (hp : ∀ z,0 ≤ p z) (ht : 0 ≤ t) (j₀ : J)
    {d : Z → record J I} {w : Z → J → I} (model : word_rows R U d w)
    (ch : ∀ z,U z → cheap p R t z)
    {x y : Z} (ax : U x) (ay : U y) (l : ans (w x) (d x)) (r : ¬ans (w y) (d y)) :
    wt (credit p R t) U ≤ (2*(fintype.card J:ℝ)+8)*t^2 :=
begin
  have E : ∀ z,¬R x z → ¬R y z → d z=distinct (w y) (w x) (key j₀ (d z)),
  { intros z a b, refine unique_row j₀ _ _,
    { by_contra v,exact b ((model y ay z).2 (iff_of_false v r)) },
    { intro v,exact a ((model x ax z).2 (iff_of_true v l)) } },
  have g : (fintype.card (J × bool):ℝ)=2*(fintype.card J:ℝ) :=
    by simp [fintype.card_prod,mul_comm],
  rw [←g],refine two_selected hp ht U (ch x ax) (ch y ay) (λ z,key j₀ (d z)) _,
  intros z a b c u f m n e,
  have k : d z=d u := (E z b c).trans ((congr_arg (distinct (w y) (w x)) e).trans (E u m n).symm),
  exact (model z a u).2 (by rw [k])
end


lemma core_bound (hp : ∀ z,0 ≤ p z) (ht : 0 ≤ t)
    {d : Z → record J I} {w : Z → J → I} (model : word_rows R U d w)
    (ch : ∀ z,U z → cheap p R t z)
    (ej : 8 ≤ fintype.card J) (ei : 4 ≤ fintype.card I) :
    wt (credit p R t) U ≤ slots J I*t^2 :=
begin
  have dj : (8:ℝ) ≤ fintype.card J := by exact_mod_cast ej,
  have di : (4:ℝ) ≤ fintype.card I := by exact_mod_cast ei,
  have early : 2*(fintype.card J:ℝ)+8 ≤ slots J I,
  { unfold slots,linarith only [dj,mul_nonneg (sub_nonneg.mpr di) (nat.cast_nonneg (fintype.card J): (0:ℝ) ≤ _)] },
  have late : 4*(fintype.card I:ℝ) ≤ slots J I,
  { unfold slots,linarith only [dj,di,mul_nonneg (sub_nonneg.mpr dj) (sub_nonneg.mpr di)] },
  obtain ⟨j⟩ : nonempty J := fintype.card_pos_iff.mp (by linarith),
  by_cases a : ∃ x,U x ∧ ans (w x) (d x),
  { obtain ⟨x,ax,l⟩ := a,
    by_cases b : ∃ y,U y ∧ ¬ans (w y) (d y),
    { obtain ⟨y,ay,r⟩ := b,
      exact (opposite hp ht j model ch ax ay l r).trans (mul_le_mul_of_nonneg_right early (sq_nonneg t)) },
    have good : ∀ z,U z → ans (w z) (d z) := λ z u,by_contra (λ m,b ⟨z,u,m⟩),
    refine one_sign hp ht (λ z,(key j (d z)).1) w _ late,
    exact λ z u v g e,(model v g z).2 ((local_ans j _ _ _ e).trans (iff_of_true (good z u) (good v g))) },
  have bad : ∀ z,U z → ¬ans (w z) (d z) := λ z u m,a ⟨z,u,m⟩,
  refine one_sign hp ht (λ z,(key j (d z)).1) w _ late,
  exact λ z u v g e,(model v g z).2 ((local_ans j _ _ _ e).trans (iff_of_false (bad z u) (bad v g)))
end

end one
end ds_audit
