/-
Q3. A dimension-free bound in the comparison between mode estimators.
Work with cleared denominators. N is the number of draws, t the blank
probability, c the normalized gain on a sample with one valid name.
-/
import .Rounding
import tactic.omega

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

variables {N c t u v D S r p : ℝ}

lemma mixed_square (hN : 1 ≤ N) (hc : 1/2 ≤ c) (hu : c ≤ 1)
    (hv : N*(1-c)^2 ≤ 1) (t : ℝ) :
    4*c*(t-c)*(N*(1-t)+t) ≤ t^2*(2-c^2) :=
begin
  have he : (N*(1-c)+c)^2 ≤ N*(2-c^2),
  { have h : 0 ≤ (N-1)*(1-N*(1-c)^2) :=
      mul_nonneg (by linarith) (by linarith),
    have g : 0 ≤ (1-c)*(1+c) := mul_nonneg (by linarith) (by linarith),
    linarith only [h,g] },
  apply le_of_mul_le_mul_left _ (show 0<N,by linarith),
  have sq := sq_nonneg (N*(t-c)-c*(N*(1-t)+t)),
  have h := mul_le_mul_of_nonneg_left he (sq_nonneg t),
  linarith only [sq,h]
end

lemma geometric_transfer (hN : 1 ≤ N) (hc : 1/2 ≤ c) (hu : c ≤ 1)
    (hv : N*(1-c)^2 ≤ 1) (ht : 0 < t) (ht' : t ≤ 1)
    (hd : t ≤ D*(N*(1-t)+t)) :
    4*c*(t-c) ≤ t*D*(2-c^2) :=
begin
  have g : 0 ≤ (1-c)*(1+c) := mul_nonneg (by linarith) (by linarith),
  have h := mul_le_mul_of_nonneg_left hd
    (mul_nonneg ht.le (show 0 ≤ 2-c^2,by linarith only [g])),
  have hpos : 0 < N*(1-t)+t := add_pos_of_nonneg_of_pos
     (mul_nonneg (by linarith) (by linarith)) ht,
  apply le_of_mul_le_mul_right _ hpos,
  linarith only [mixed_square hN hc hu hv t,h]
end

lemma extract_u (hc : 1/2 ≤ c) (h : c*(u^2+v^2) ≤ v) : 2*c*u ≤ 1 :=
begin
  have h₁ := mul_le_mul_of_nonneg_left h (show 0≤c,by linarith),
  have h₂ := sq_nonneg (2*c*u-1),
  have h₃ := sq_nonneg (2*c*v-1),
  linarith only [h₁,h₂,h₃]
end

lemma u_quad (hc : 1/2 ≤ c) (h : c*(u^2+v^2) ≤ v) (hd : 0 ≤ D)
    (hle : D ≤ c) : 8*c^2*(u-D*u^2) ≤ 4*c-2*D :=
begin
  have a := extract_u hc h,
  have b := mul_le_mul_of_nonneg_left a hd,
  have k := mul_nonneg (show 0 ≤ 1-2*c*u,by linarith only [a])
    (show 0 ≤ 2*c-D*(1+2*c*u),by linarith only [b,hle]),
  linarith only [k]
end

lemma v_quad (hd : 0 ≤ D) (hv : 0 ≤ v) (hs : 2*S ≤ D) :
    8*(S*v-D*v^2) ≤ D :=
begin
  have h := mul_le_mul_of_nonneg_right hs hv,
  have g := mul_nonneg hd (sq_nonneg (4*v-1)),
  linarith only [h,g,hd]
end

/-- The two comparison inequalities imply a half-unit ceiling on n times
the regret. The geometric inputs refer to S=t^n, D=t*(1+t+...+t^(n-1))/n. -/
lemma half_bound (hN : 1 ≤ N) (hc : 1/2 ≤ c) (hu : c ≤ 1) (hw : N*(1-c)^2 ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : t ≤ D*(N*(1-t)+t)) (hl : 0 < D)
    (hs : t*S ≤ D^2) (hv : 0 ≤ v) (h : c*(u^2+v^2) ≤ v)
    (first : 4*D*r ≤ t) (second : r ≤ t*(u+S*v-D*(u^2+v^2))) :
    r ≤ 1/2 :=
begin
  by_cases small : t ≤ 2*D,
  { apply le_of_mul_le_mul_left _ hl, linarith only [first,small] },
  have ls : 2*S ≤ D,
  { apply le_of_mul_le_mul_left _ ht,
    linarith only [hs,mul_le_mul_of_nonneg_right (le_of_not_ge small) hl.le] },
  have dd : D ≤ c := by linarith only [small,ht',hc],
  have ub := u_quad hc h hl.le dd,
  have vb := mul_le_mul_of_nonneg_left (v_quad hl.le hv ls) (sq_nonneg c),
  have tr := geometric_transfer hN hc hu hw ht ht' hd,
  have C : 0 < c := by linarith only [hc],
  have U := mul_le_mul_of_nonneg_left ub ht.le,
  have V := mul_le_mul_of_nonneg_left vb ht.le,
  apply le_of_mul_le_mul_left _ (pow_pos C 2),
  linarith only [U,V,tr,mul_le_mul_of_nonneg_left second (sq_nonneg c)]
end

end mode

end agnostic
end ds_audit
