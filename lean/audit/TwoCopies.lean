/-
The integrality used for two observations. Every result applies to a deterministic response to the ordered sample.
-/
import .TwoDraw

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace duo
open tab


variables {sq : bool} {W : policy} {v : ℝ}

def left (W : policy) (i j : tab) := digit (W i j).1 + digit (W j i).1
def right (W : policy) (i j : tab) := digit (W i j).2 + digit (W j i).2

lemma left_le (W : policy) (i j : tab) : left W i j ≤ 2 :=
by unfold left; linarith only [digit_le (W i j).1,digit_le (W j i).1]
lemma right_le (W : policy) (i j : tab) : right W i j ≤ 2 :=
by unfold right; linarith only [digit_le (W i j).2,digit_le (W j i).2]
lemma left_nn (W : policy) (i j : tab) : 0 ≤ left W i j :=
add_nonneg (digit_nn _) (digit_nn _)
lemma right_nn (W : policy) (i j : tab) : 0 ≤ right W i j :=
add_nonneg (digit_nn _) (digit_nn _)

lemma one_of_pos {i j : bool} (h : 0 < digit i + digit j) :
  1 ≤ digit i + digit j :=
by cases i; cases j; norm_num at *
lemma one_of_lt {i j : bool} (h : digit i + digit j < 2) :
  digit i + digit j ≤ 1 :=
by cases i; cases j; norm_num at *

lemma small_six {i j k l m n : bool}
  (h : digit i + digit j + digit k + digit l + digit m + digit n < 2) :
  digit i + digit j + digit k + digit l + digit m + digit n ≤ 1 :=
begin
  unfold digit at *,
  have p : (if i then 1 else 0 : ℕ)+(if j then 1 else 0)+(if k then 1 else 0)+
    (if l then 1 else 0)+(if m then 1 else 0)+(if n then 1 else 0) < 2 :=
      by exact_mod_cast h,
  have b := nat.le_of_lt_succ p,
  exact_mod_cast b
end

structure copies (W : policy) : Prop :=
(aa : digit (W a a).1 = 0)
(bb : digit (W b b).1 = 1)
(cc : digit (W c c).2 = 0)
(dd : digit (W d d).2 = 1)
(ab : left W a b = 1)
(cd : right W c d = 1)

lemma must_copy (safeW : safe sq W v) (hv : v < 1/5) : copies W :=
begin
  have ha : digit (W a a).1 = 0,
  { have h := safeW (ff,ff) (or.inl (by simp)) 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at h,
    exact (digit_options _).resolve_right (λ hh,by linarith only [h,hv,hh]) },
  have hb : digit (W b b).1 = 1,
  { have h := safeW (tt,ff) (or.inl (by simp)) 0 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at h,
    exact (digit_options _).resolve_left (λ hh,by linarith only [h,hv,hh]) },
  have hc : digit (W c c).2 = 0,
  { have h := safeW (ff,ff) (or.inl (by simp)) 0 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at h,
    exact (digit_options _).resolve_right (λ hh,by linarith only [h,hv,hh]) },
  have hd : digit (W d d).2 = 1,
  { have h := safeW (ff,tt) (or.inl (by simp)) 0 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at h,
    exact (digit_options _).resolve_left (λ hh,by linarith only [h,hv,hh]) },
  refine ⟨ha,hb,hc,hd,_,_⟩,
  { have p := safeW (ff,ff) (or.inl (by simp)) 3 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at p,
    have q := safeW (tt,ff) (or.inl (by simp)) 1 3 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at q,
    exact le_antisymm (one_of_lt (by linarith only [p,ha,hb,hv]))
      (one_of_pos (by linarith only [q,ha,hb,hv])) },
  { have p := safeW (ff,ff) (or.inl (by simp)) 0 0 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at p,
    have q := safeW (ff,tt) (or.inl (by simp)) 0 0 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at q,
    exact le_antisymm (one_of_lt (by linarith only [p,hc,hd,hv]))
      (one_of_pos (by linarith only [q,hc,hd,hv])) }
end

end duo

end agnostic
end ds_audit
