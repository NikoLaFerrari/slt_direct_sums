/-
Q3. Positive certificates for three, four and five observations.
-/
import .ModeDisk

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

/-- Degree 4 certificate on the short interval. -/
lemma polynomial3 (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 13/20) :
    0 ≤ (4/11)^2-t^2+4*(4/11)*t*factor 3 t-2*(4/11)*t*t^3 :=
begin
  have g : 0 ≤ (13/20:ℝ)-t := sub_nonneg.mpr h,
  have main : 0 ≤
      (2560000/3455881)*(13/20-t)^4 +
      (10240000/3455881)*t^1*(13/20-t)^3 +
      (33438800/10367643)*t^2*(13/20-t)^2 +
      (13171040/10367643)*t^3*(13/20-t)^1 +
      (258872/10367643)*t^4 := by positivity,
  have q : series 3 t = t^0+t^1+t^2,
  { norm_num [series, sum_range_succ] },
  unfold factor, rw [q],
  convert main using 1, norm_num, ring
end

lemma small3 {c t u v r : ℝ} (g : constraints 3 t c u v r) :
    r ≤ 4/11 :=
begin
  refine up_to (by norm_num) g (by norm_num : (0:ℝ) ≤ 13/20)
    (by norm_num) (by norm_num) _ polynomial3,
  norm_num [series,sum_range_succ]
end

/-- Degree 5 certificate on the short interval. -/
lemma polynomial4 (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 3/4) :
    0 ≤ (5/12)^2-t^2+4*(5/12)*t*factor 4 t-2*(5/12)*t*t^4 :=
begin
  have g : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr h,
  have main : 0 ≤
      (1600/2187)*(3/4-t)^5 +
      (8000/2187)*t^1*(3/4-t)^4 +
      (12976/2187)*t^2*(3/4-t)^3 +
      (8548/2187)*t^3*(3/4-t)^2 +
      (3383/2187)*t^4*(3/4-t)^1 +
      (1999/8748)*t^5 := by positivity,
  have q : series 4 t = t^0+t^1+t^2+t^3,
  { norm_num [series, sum_range_succ] },
  unfold factor, rw [q],
  convert main using 1, norm_num, ring
end

lemma small4 {c t u v r : ℝ} (g : constraints 4 t c u v r) :
    r ≤ 5/12 :=
begin
  refine up_to (by norm_num) g (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num) (by norm_num) _ polynomial4,
  norm_num [series,sum_range_succ]
end

/-- Degree 6 certificate on the short interval. -/
lemma polynomial5 (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 3/4) :
    0 ≤ (5/12)^2-t^2+4*(5/12)*t*factor 5 t-2*(5/12)*t*t^5 :=
begin
  have g : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr h,
  have main : 0 ≤
      (6400/6561)*(3/4-t)^6 +
      (12800/2187)*t^1*(3/4-t)^5 +
      (27392/2187)*t^2*(3/4-t)^4 +
      (77888/6561)*t^3*(3/4-t)^3 +
      (10832/2187)*t^4*(3/4-t)^2 +
      (3116/2187)*t^5*(3/4-t)^1 +
      (2567/13122)*t^6 := by positivity,
  have q : series 5 t = t^0+t^1+t^2+t^3+t^4,
  { norm_num [series, sum_range_succ] },
  unfold factor, rw [q],
  convert main using 1, norm_num, ring
end

lemma small5 {c t u v r : ℝ} (g : constraints 5 t c u v r) :
    r ≤ 5/12 :=
begin
  refine up_to (by norm_num) g (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num) (by norm_num) _ polynomial5,
  norm_num [series,sum_range_succ]
end


end mode

end agnostic
end ds_audit
