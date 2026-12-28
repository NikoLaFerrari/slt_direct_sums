/-
The short windows use six ternary priors. An opposed binary pair handles
all subsequent sample sizes.
-/
import .WitnessLonger
import .WitnessCounts
import .WitnessBinary

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {n : ℕ} [nonempty (fin n)] {L : ℝ}

lemma window3 (lo : 3 ≤ n) (hi : n ≤ 3) (lim : cap_mode (fin n) tri L) :
   4/11 ≤ (n:ℝ)*L :=
begin
  have E := prior_cost (by norm_num : (1:ℝ)≤3) (longer lim hi),
  rw [count3] at E, norm_num at E,
  have lower : ((3:ℝ)) ≤ n := by exact_mod_cast lo,
  exact (show 4/11 ≤ (3:ℝ)*L,by linarith only [E]).trans
    (mul_le_mul_of_nonneg_right lower (by linarith only [E] : 0 ≤ L))
end

lemma window4 (lo : 4 ≤ n) (hi : n ≤ 4) (lim : cap_mode (fin n) tri L) :
   5/12 ≤ (n:ℝ)*L :=
begin
  have E := prior_cost (by norm_num : (1:ℝ)≤3) (longer lim hi),
  rw [count4] at E, norm_num at E,
  have lower : ((4:ℝ)) ≤ n := by exact_mod_cast lo,
  exact (show 5/12 ≤ (4:ℝ)*L,by linarith only [E]).trans
    (mul_le_mul_of_nonneg_right lower (by linarith only [E] : 0 ≤ L))
end

lemma window5 (lo : 5 ≤ n) (hi : n ≤ 5) (lim : cap_mode (fin n) tri L) :
   5/12 ≤ (n:ℝ)*L :=
begin
  have E := prior_cost (by norm_num : (1:ℝ)≤2) (longer lim hi),
  rw [count5] at E, norm_num at E,
  have lower : ((5:ℝ)) ≤ n := by exact_mod_cast lo,
  exact (show 5/12 ≤ (5:ℝ)*L,by linarith only [E]).trans
    (mul_le_mul_of_nonneg_right lower (by linarith only [E] : 0 ≤ L))
end

lemma window6 (lo : 6 ≤ n) (hi : n ≤ 6) (lim : cap_mode (fin n) tri L) :
   1/2 ≤ (n:ℝ)*L :=
begin
  have E := prior_cost (by norm_num : (1:ℝ)≤2) (longer lim hi),
  rw [count6] at E, norm_num at E,
  have lower : ((6:ℝ)) ≤ n := by exact_mod_cast lo,
  exact (show 1/2 ≤ (6:ℝ)*L,by linarith only [E]).trans
    (mul_le_mul_of_nonneg_right lower (by linarith only [E] : 0 ≤ L))
end

lemma window9 (lo : 7 ≤ n) (hi : n ≤ 9) (lim : cap_mode (fin n) tri L) :
   1/2 ≤ (n:ℝ)*L :=
begin
  have E := prior_cost (by norm_num : (1:ℝ)≤2) (longer lim hi),
  rw [count9] at E, norm_num at E,
  have lower : ((7:ℝ)) ≤ n := by exact_mod_cast lo,
  exact (show 1/2 ≤ (7:ℝ)*L,by linarith only [E]).trans
    (mul_le_mul_of_nonneg_right lower (by linarith only [E] : 0 ≤ L))
end

lemma window15 (lo : 10 ≤ n) (hi : n ≤ 15) (lim : cap_mode (fin n) tri L) :
   1/2 ≤ (n:ℝ)*L :=
begin
  have E := prior_cost (by norm_num : (1:ℝ)≤2) (longer lim hi),
  rw [count15] at E, norm_num at E,
  have lower : ((10:ℝ)) ≤ n := by exact_mod_cast lo,
  exact (show 1/2 ≤ (10:ℝ)*L,by linarith only [E]).trans
    (mul_le_mul_of_nonneg_right lower (by linarith only [E] : 0 ≤ L))
end

theorem sufficient (hn : 3≤n) (two : cap_mode (fin n) bool L)
    (three : cap_mode (fin n) tri L) :
    threshold n ≤ (n:ℝ)*L :=
begin
  unfold threshold,
  split_ifs with a b,
  { exact window3 hn a.le three },
  { rcases b with b|b,
    { exact window4 b.ge b.le three },
    { exact window5 b.ge b.le three } },
  { by_cases s : n ≤ 6, { exact window6 (by omega) s three },
    by_cases v : n ≤ 9, { exact window9 (by omega) v three },
    by_cases r : n ≤ 15, { exact window15 (by omega) r three },
    have B := large_binary (by rw [fintype.card_fin]; omega : 16 ≤ fintype.card (fin n)) two,
    simpa [len] using B }
end

end mode

end agnostic
end ds_audit
