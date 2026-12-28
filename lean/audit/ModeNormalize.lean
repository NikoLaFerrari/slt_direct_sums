/-
Q3. Normalize the inequalities on the active masses. V is the sum of
squared deviations from their mean. z and y refer to the upper and lower
extreme, respectively.
-/
import .ModeDisk

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

variables {n : ℕ} {m R L S T t y z c V : ℝ}

lemma coarse_bound (hm : 1 < m) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (h : T*(1-t) = 1-S) (hy : m*y ≤ 1-t)
    (hV : m*z^2 ≤ (m-1)*V) (hf : R ≤ z+S*y-T*V) : 4*T*R ≤ 1 :=
begin
  have pm : 0 < m := by linarith,
  have hu : 4*m*T*(z-T*V) ≤ m-1,
  { have hq := sq_nonneg (2*m*T*z-(m-1)),
    have hv := mul_le_mul_of_nonneg_left hV (mul_nonneg pm.le (sq_nonneg T)),
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hm),
    linarith only [hq,hv] },
  have hl : 4*m*T*S*y ≤ 1,
  { have lo := mul_le_mul_of_nonneg_left hy (mul_nonneg hT hS),
    have js := congr_arg (λ a : ℝ, a*S) h, dsimp only at js,
    linarith only [lo,js,sq_nonneg (2*S-1)] },
  have hf' := mul_le_mul_of_nonneg_left hf (mul_nonneg pm.le hT),
  apply le_of_mul_le_mul_left _ pm,
  linarith only [hu,hl,hf']
end

def rescale (n : ℕ) (t a : ℝ) : ℝ := n*a/t

lemma use_disk (hn : 0<n) (ht : 0<t) (hc : 1/2 ≤ c)
    (var : z^2+y^2 ≤ V) (pay : (n:ℝ)*c*V ≤ t*y) :
    c*((rescale n t z)^2+(rescale n t y)^2) ≤ rescale n t y :=
begin
  have pn : (0:ℝ) < n := nat.cast_pos.mpr hn,
  have ub := (mul_le_mul_of_nonneg_left var
    (mul_nonneg pn.le (show 0 ≤ c, by linarith))).trans pay,
  unfold rescale,
  apply le_of_mul_le_mul_left _ (pow_pos ht 2),
  rw [show t^2*(c*((n*z/t)^2+(n*y/t)^2)) = (n:ℝ)^2*c*(z^2+y^2),
    by field_simp [ht.ne']; ring,
    show t^2*(n*y/t) = (n:ℝ)*t*y, by field_simp [ht.ne']; ring],
  linarith only [mul_le_mul_of_nonneg_left ub pn.le]
end

lemma use_fine (hn : 0 < n) (ht : 0<t)
    (var : z^2+y^2 ≤ V) (hf : R ≤ z+t^n*y-series n t*V) :
    (n:ℝ)*R ≤ t*(rescale n t z+t^n*rescale n t y-
      factor n t*((rescale n t z)^2+(rescale n t y)^2)) :=
begin
  have pn : (0:ℝ) < n := nat.cast_pos.mpr hn,
  have h := mul_le_mul_of_nonneg_left var (series_pos hn ht).le,
  have ub : R ≤ z+t^n*y-series n t*(z^2+y^2) := by linarith only [hf,h],
  refine (mul_le_mul_of_nonneg_left ub pn.le).trans (le_of_eq _),
  unfold factor rescale,
  field_simp [pn.ne',ht.ne'], ring
end

lemma normalize (hn : 0<n) (ht : 0<t) (ht' : t ≤ 1)
    (hm : 1 < m) (hc : 1/2 ≤ c) (hu : c ≤ 1) (hw : (n:ℝ)*(1-c)^2 ≤ 1)
    (hy : 0 ≤ y) (hy' : m*y ≤ 1-t)
    (var : z^2+y^2 ≤ V) (hV : m*z^2 ≤ (m-1)*V)
    (first : R ≤ z+t^n*y-series n t*V)
    (second : R ≤ L+t^(n-1)*(t*y-n*c*V)) (bad : L < R) :
    constraints n t c (rescale n t z) (rescale n t y) (n*R) :=
begin
  have pn : (0:ℝ) < n := nat.cast_pos.mpr hn,
  have pay : (n:ℝ)*c*V ≤ t*y,
  { by_contra v,
    have b := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht.le (n-1))
       (sub_nonpos.mpr (le_of_not_ge v)),
    linarith only [bad,b,second] },
  refine ⟨ht,ht',hc,hu,hw,div_nonneg (mul_nonneg pn.le hy) ht.le,
    use_disk hn ht hc var pay,_,use_fine hn ht var first⟩,
  have hb := coarse_bound hm (series_pos hn ht).le (pow_nonneg ht.le n)
    (series_mul n t) hy' hV first,
  rw [show 4*factor n t*(n*R) = t*(4*series n t*R), by
    unfold factor; field_simp [pn.ne']; ring],
  simpa using mul_le_mul_of_nonneg_left hb ht.le
end

end mode

end agnostic
end ds_audit
