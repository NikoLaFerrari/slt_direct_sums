/-
Q3. A feasibility test for small sample sizes. The multiplier is chosen
to give a sum of two squares after clearing all denominators.
-/
import .ModePowers

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

variables {n : ℕ} {S D t c u v p r : ℝ}

/-- The two inequalities from comparing the deterministic mode with
copying a valid name and with first filling each blank uniformly. -/
structure constraints (n : ℕ) (t c u v r : ℝ) : Prop :=
(tpos : 0 < t)
(tle : t ≤ 1)
(clo : 1/2 ≤ c)
(chi : c ≤ 1)
(moment : (n:ℝ)*(1-c)^2 ≤ 1)
(vpos : 0 ≤ v)
(disk : c*(u^2+v^2) ≤ v)
(coarse : 4*factor n t*r ≤ t)
(fine : r ≤ t*(u+t^n*v-factor n t*(u^2+v^2)))

lemma cap_half (hn : 0<n) (g : constraints n t c u v r) : r ≤ 1/2 :=
begin
  obtain ⟨hl,hd,hs⟩ := geo_data hn g.tpos g.tle,
  have ge : (1:ℝ) ≤ n := by exact_mod_cast hn,
  exact half_bound ge g.clo g.chi g.moment g.tpos g.tle hd hl hs g.vpos
    g.disk g.coarse g.fine
end

lemma fit (ht : 0<t) (hd : 0<D) (disk : u^2+v^2 ≤ 2*v)
    (fine : r ≤ t*(u+S*v-D*(u^2+v^2)))
    (hs : t*S ≤ p) (h : 0 ≤ p^2-t^2+4*p*t*D-2*p*t*S) :
    r ≤ p :=
begin
  let k := 2*t*D+(p-t*S),
  have hk : 0 < k := add_pos_of_pos_of_nonneg
    (mul_pos (by linarith only [ht]) hd) (sub_nonneg.mpr hs),
  have h₁ := mul_le_mul_of_nonneg_left disk (sub_nonneg.mpr hs),
  have h₂ : 2*r ≤ 2*t*u+2*p*v-k*(u^2+v^2) := by
    dsimp only [k]; linarith only [fine,h₁],
  have h₃ : p^2+t^2 ≤ 2*k*p := by dsimp only [k]; linarith only [h],
  apply le_of_mul_le_mul_left _ hk,
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ hk.le,
    sq_nonneg (t-k*u),sq_nonneg (p-k*v)]
end

lemma up_to (hn : 0 < n) (g : constraints n t c u v r) {h : ℝ}
    (hh : 0 ≤ h) (hp : 0 ≤ p) (hs : h*h^n ≤ p)
    (hc : (n:ℝ) ≤ 4*p*series n h)
    (w : ∀ a : ℝ, 0 ≤ a → a ≤ h →
       0 ≤ p^2-a^2+4*p*a*factor n a-2*p*a*a^n) :
    r ≤ p :=
begin
  rcases le_total t h with sm|la,
  { have d := mul_le_mul_of_nonneg_right g.clo (add_nonneg (sq_nonneg u) (sq_nonneg v)),
    have ub := mul_le_mul sm (pow_le_pow_of_le_left g.tpos.le sm n)
       (pow_nonneg g.tpos.le n) hh,
    exact fit g.tpos (geo_data hn g.tpos g.tle).1 (by linarith only [g.disk,d])
      g.fine (ub.trans hs) (w t g.tpos.le sm) },
  { have m : series n h ≤ series n t :=
      sum_le_sum (λ i _,pow_le_pow_of_le_left hh la i),
    have a : (n:ℝ) ≤ 4*p*series n t :=
      hc.trans (mul_le_mul_of_nonneg_left m (by linarith only [hp])),
    have b : t ≤ 4*factor n t*p,
    { have N : (0:ℝ)<n := nat.cast_pos.mpr hn,
      unfold factor, rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff N],
      linarith only [mul_le_mul_of_nonneg_left a g.tpos.le] },
    exact le_of_mul_le_mul_left (g.coarse.trans b)
      (mul_pos (by norm_num) (geo_data hn g.tpos g.tle).1) }
end

end mode

end agnostic
end ds_audit
