/-
Each realizable pair on different inputs allows one mistaken test among its eight equiprobable triples.
-/
import .TwoCopies

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace duo
open tab

variables {sq : bool} {W : policy} {v : ℝ}

lemma edge_ac (safeW : safe sq W v) (hv : v < 1/5) (k : copies W) :
  digit (W c c).1 + digit (W a a).2 + left W a c + right W a c ≤ 1 :=
begin
  have h := safeW (ff,ff) (or.inl (by simp)) 1 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
  norm_num [regret,mix,value] at h,
  have low : digit (W c c).1 + digit (W a a).2 +
    digit (W a c).1 + digit (W c a).1 +
    digit (W a c).2 + digit (W c a).2 < 2,
  { linarith only [k.aa,k.cc,h,hv] },
  have g := small_six low,
  unfold left right,
  linarith only [g]
end

lemma edge_ad (safeW : safe sq W v) (hv : v < 1/5) (k : copies W) :
  digit (W d d).1 + (1 - digit (W a a).2) + left W a d + (2 - right W a d) ≤ 1 :=
begin
  have h := safeW (ff,tt) (or.inl (by simp)) 1 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
  norm_num [regret,mix,value] at h,
  have low : digit (W d d).1 + digit (bnot (W a a).2) +
    digit (W a d).1 + digit (W d a).1 +
    digit (bnot (W a d).2) + digit (bnot (W d a).2) < 2,
  { simp only [digit_flip], linarith only [k.aa,k.dd,h,hv] },
  have g := small_six low,
  simp only [digit_flip] at g,
  unfold left right,
  linarith only [g]
end

lemma edge_bc (safeW : safe sq W v) (hv : v < 1/5) (k : copies W) :
  (1 - digit (W c c).1) + digit (W b b).2 + (2 - left W b c) + right W b c ≤ 1 :=
begin
  have h := safeW (tt,ff) (or.inl (by simp)) 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
  norm_num [regret,mix,value] at h,
  have low : digit (bnot (W c c).1) + digit (W b b).2 +
    digit (bnot (W b c).1) + digit (bnot (W c b).1) +
    digit (W b c).2 + digit (W c b).2 < 2,
  { simp only [digit_flip], linarith only [k.bb,k.cc,h,hv] },
  have g := small_six low,
  simp only [digit_flip] at g,
  unfold left right,
  linarith only [g]
end

lemma edge_bd (safeW : safe tt W v) (hv : v < 1/5) (k : copies W) :
  (1 - digit (W d d).1) + (1 - digit (W b b).2) + (2 - left W b d) + (2 - right W b d) ≤ 1 :=
begin
  have h := safeW (tt,tt) (or.inr rfl) 0 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
  norm_num [regret,mix,value] at h,
  have low : digit (bnot (W d d).1) + digit (bnot (W b b).2) +
    digit (bnot (W b d).1) + digit (bnot (W d b).1) +
    digit (bnot (W b d).2) + digit (bnot (W d b).2) < 2,
  { simp only [digit_flip], linarith only [k.bb,k.dd,h,hv] },
  have g := small_six low,
  simp only [digit_flip] at g,
  unfold left right,
  linarith only [g]
end

end duo

end agnostic
end ds_audit
