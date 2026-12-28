/-
A uniform quadratic remainder even when the moved atom has arbitrarily
small mass. The drift may be any sample-dependent selection in [-1,1].
-/
import .TransferTaylor

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

variables {I Z : Type} [fintype Z] [fintype I] {p r : Z → ℝ} {x : Z} {h : ℝ}

def slope (p r : Z → ℝ) (x : Z) (F S : (I → Z) → ℝ) :=
  ∑ i : I, avg (samples p) (λ z,effect r x F i z+S z)

lemma slope_eq (p r : Z → ℝ) (x : Z) (F S : (I → Z) → ℝ) :
    slope p r x F S = (∑ i : I,avg (samples p) (effect r x F i))+len I*avg (samples p) S :=
by unfold slope len; simp_rw [avg_add];rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]

theorem uniform_remainder (hp : law p) (hr : law r) (lo : 0 ≤ h) (hi : h ≤ p x)
    {F G S : (I → Z) → ℝ} (f : stable F 1) (s : stable S 2)
    (g : ∀ z,F z+len I*h*S z ≤ G z) :
    avg (samples p) F + h*slope p r x F S -
      (3*(len I)^2-len I)*h^2 ≤ avg (samples (move p r x h)) G :=
begin
  have a := quadratic hp hr lo hi f univ,
  have b := change_lower hp hr lo hi s univ,
  rw [card_univ,finish] at a b,
  have c := avg_le (sample_law (move_law hp hr lo hi)) g,
  rw [avg_add,avg_scale] at c,
  have nn : 0 ≤ len I := nat.cast_nonneg _,
  have d := mul_le_mul_of_nonneg_left b (mul_nonneg nn lo),
  rw [slope_eq],unfold len at *,
  linarith only [a,c,d]
end

/-- A one-sided test of optimality. It works for every selection at ties. -/
theorem necessary (hp : law p) (hr : law r) (pos : 0 < p x)
    {F S : (I → Z) → ℝ} (f : stable F 1) (s : stable S 2)
    {G : ℝ → (I → Z) → ℝ} (g : ∀ h : ℝ,0 ≤ h → h ≤ p x → ∀ z,F z+len I*h*S z ≤ G h z)
    {a : ℝ} (opt : ∀ h : ℝ,0 ≤ h → h ≤ p x →
      avg (samples (move p r x h)) (G h) ≤ avg (samples p) F+h*a) :
    slope p r x F S ≤ a :=
begin
  let L := 3*(len I)^2,
  have n : 0 ≤ len I := nat.cast_nonneg _,
  have c : 0 < L+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sq_nonneg _)) zero_lt_one,
  by_contra q,
  have u := sub_pos.mpr (lt_of_not_ge q),
  let h := min (p x) ((slope p r x F S-a)/(L+1)),
  have hh : 0 < h := lt_min pos (div_pos u c),
  have k : h ≤ p x := min_le_left _ _,
  have lim : h ≤ (slope p r x F S-a)/(L+1) := min_le_right _ _,
  have y := mul_le_mul_of_nonneg_left ((le_div_iff c).mp lim) hh.le,
  have b := (uniform_remainder hp hr hh.le k f s (g h hh.le k)).trans (opt h hh.le k),
  have t := mul_pos (add_pos_of_nonneg_of_pos n zero_lt_one) (mul_self_pos.mpr hh.ne'),
  dsimp only [L] at y,
  linarith only [b,y,t]
end

end transfer
end ds_audit
