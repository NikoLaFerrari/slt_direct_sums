/-
Q3. All sample sizes from three on. Combine the two comparison
inequalities with the extremal and variance bounds for the active masses.
-/
import .ModePanel
import .ModeNormalize

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

/-- A sufficient lower bound for n L_m(n), m ≥ 3. -/
def threshold (n : ℕ) : ℝ := if n=3 then 4/11 else if n=4 ∨ n=5 then 5/12 else 1/2

lemma below_threshold {n : ℕ} (hn : 0 < n) {t c u v r : ℝ}
    (g : constraints n t c u v r) : r ≤ threshold n ∧ r ≤ 1/2 :=
begin
  have hh := cap_half hn g,
  refine ⟨_,hh⟩,
  unfold threshold,
  split_ifs with h k,
  { subst n, exact small3 g },
  { rcases k with rfl|rfl,
    { exact small4 g },
    { exact small5 g } },
  { exact hh }
end

/-- R is the excess after dropping blanks, L the value in the symbol
experiment. The series is 1 + t + ... + t^(n-1). The second comparison
weights the one-hit term by n*t^(n-1). -/
theorem comparison {n : ℕ} {m R L t y z c V : ℝ}
    (hn : 3≤n) (ht : 0<t) (ht' : t ≤ 1)
    (hm : 1 < m) (hc : 1/2 ≤ c) (hu : c ≤ 1) (hw : (n:ℝ)*(1-c)^2 ≤ 1)
    (hy : 0 ≤ y) (hy' : m*y ≤ 1-t)
    (var : z^2+y^2 ≤ V) (hV : m*z^2 ≤ (m-1)*V)
    (first : R ≤ z+t^n*y-series n t*V)
    (second : R ≤ L+t^(n-1)*(t*y-n*c*V)) :
    (L < R → (n:ℝ)*R ≤ threshold n ∧ (n:ℝ)*R ≤ 1/2) ∧
    (threshold n ≤ (n:ℝ)*L → R ≤ L) :=
begin
  have pn : 0 < n := by omega,
  have g : L < R → (n:ℝ)*R ≤ threshold n ∧ (n:ℝ)*R ≤ 1/2 :=
    λ h,below_threshold pn
      (normalize pn ht ht' hm hc hu hw hy hy' var hV first second h),
  refine ⟨g,_⟩,
  intro h, by_contra v,
  exact v (le_of_mul_le_mul_left ((g (lt_of_not_ge v)).1.trans h)
    (nat.cast_pos.mpr pn))
end

end mode

end agnostic
end ds_audit
