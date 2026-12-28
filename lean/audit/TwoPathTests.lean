/-
Rational laws forcing the path response counts. All probabilities in the tests are supplied as unnormalized weights.
-/
import .TwoEdges

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace duo
open tab

variables {W : policy} {v : ℝ}

structure defaults (W : policy) : Prop :=
(aa : digit (W a a).2 = 0)
(bb : digit (W b b).2 = 0)
(cc : digit (W c c).1 = 0)
(dd : digit (W d d).1 = 0)
(ad₁ : left W a d = 0)
(ad₂ : right W a d = 2)
(bc₁ : left W b c = 2)
(bc₂ : right W b c = 0)

lemma path_defaults (safeW : safe ff W v) (hv : v < 265/1536) (k : copies W) :
  defaults W :=
begin
  have sm : v < 1/5 := by linarith only [hv],
  have ac := edge_ac safeW sm k,
  have ad := edge_ad safeW sm k,
  have bc := edge_bc safeW sm k,
  have forced₁ : 1 + digit (W c c).1 ≤ right W a d :=
    by linarith only [ac,ad,left_nn W a c,right_nn W a c,left_nn W a d,digit_nn (W d d).1],
  have forced₂ : 1 + digit (W a a).2 ≤ left W b c :=
    by linarith only [ac,bc,left_nn W a c,right_nn W a c,right_nn W b c,digit_nn (W b b).2],
  have hc : digit (W c c).1 = 0,
  { have h := safeW (ff,ff) (or.inl (by simp)) 3 0 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at h,
    have p := k.cd,
    unfold right at forced₁ p,
    refine (digit_options _).resolve_right (λ hh,_),
    linarith only [h,hv,hh,forced₁,k.dd,p,digit_nn (W a a).1,digit_nn (W a a).2,
      digit_nn (W c c).2,digit_nn (W d d).1,
      digit_nn (W a c).1,digit_nn (W c a).1,digit_nn (W a c).2,digit_nn (W c a).2,
      digit_nn (W a d).1,digit_nn (W d a).1,digit_nn (W c d).1,digit_nn (W d c).1] },
  have ha : digit (W a a).2 = 0,
  { have h := safeW (ff,ff) (or.inl (by simp)) 6 1 3 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at h,
    have p := k.ab,
    unfold left at forced₂ p,
    refine (digit_options _).resolve_right (λ hh,_),
    linarith only [h,hv,hh,forced₂,k.bb,p,digit_nn (W c c).2,digit_nn (W c c).1,
      digit_nn (W a a).1,digit_nn (W b b).2,
      digit_nn (W a c).1,digit_nn (W c a).1,digit_nn (W a c).2,digit_nn (W c a).2,
      digit_nn (W b c).2,digit_nn (W c b).2,digit_nn (W a b).2,digit_nn (W b a).2] },
  have h₁ := left_nn W a d,
  have h₂ := right_le W a d,
  have h₃ := left_le W b c,
  have h₄ := right_nn W b c,
  have h₅ := digit_nn (W b b).2,
  have h₆ := digit_nn (W d d).1,
  refine ⟨ha,_,hc,_,_,_,_,_⟩;
    linarith only [ad,bc,ha,hc,h₁,h₂,h₃,h₄,h₅,h₆]
end

lemma path_leaf_counts (safeW : safe ff W v) (hv : v < 265/1536)
  (k : copies W) (p : defaults W) :
  1 ≤ left W b d ∧ 1 ≤ right W b d :=
begin
  have g := safeW (tt,ff) (or.inl (by simp)) 0 4 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at g,
  have h := safeW (ff,tt) (or.inl (by simp)) 0 1 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at h,
  have xl := left_le W b d,
  have yl := right_le W b d,
  unfold left at xl, unfold right at yl,
  split; apply one_of_pos; linarith only [g,h,hv,p.dd,p.bb,k.dd,k.bb,xl,yl]
end

lemma path_lower (safeW : safe ff W v) : 265/1536 ≤ v :=
begin
  by_contra ht, have hv := lt_of_not_ge ht,
  have k := must_copy safeW (by linarith only [hv]),
  have p := path_defaults safeW hv k,
  obtain ⟨x,y⟩ := path_leaf_counts safeW hv k p,
  have g := safeW (tt,ff) (or.inl (by simp)) 0 12 29 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at g,
  have h := safeW (ff,tt) (or.inl (by simp)) 29 7 0 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at h,
  have l := left_le W c d, have r := right_le W a b,
  have ab := k.ab, have cd := k.cd,
  have f := p.ad₁, have f' := p.ad₂,
  have j := p.bc₁, have j' := p.bc₂,
  unfold left at x l ab f j, unfold right at y r cd f' j',
  linarith only [g,h,hv,x,y,l,r,ab,cd,f,f',j,j',k.aa,k.bb,k.cc,k.dd,p.aa,p.bb,p.cc,p.dd]
end

end duo

end agnostic
end ds_audit
