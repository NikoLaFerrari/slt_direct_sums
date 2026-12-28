/-
The four uniform tests force the cycle. Two biased laws then cancel the remaining prediction after a conflict.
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

structure cycle (W : policy) : Prop :=
(bb : digit (W b b).2 = 1 - digit (W a a).2)
(cc : digit (W c c).1 = 1 - digit (W a a).2)
(dd : digit (W d d).1 = digit (W a a).2)
(ac₁ : left W a c = 0)
(ac₂ : right W a c = 0)
(ad₁ : left W a d = 0)
(ad₂ : right W a d = 2)
(bc₁ : left W b c = 2)
(bc₂ : right W b c = 0)
(bd₁ : left W b d = 2)
(bd₂ : right W b d = 2)

lemma four_edges (safeW : safe tt W v) (hv : v < 1/5) (k : copies W) :
  cycle W :=
begin
  have ac := edge_ac safeW hv k,
  have ad := edge_ad safeW hv k,
  have bc := edge_bc safeW hv k,
  have bd := edge_bd safeW hv k,
  have x₁ := left_nn W a c,
  have y₁ := right_nn W a c,
  have x₂ := left_nn W a d,
  have y₂ := right_le W a d,
  have x₃ := left_le W b c,
  have y₃ := right_nn W b c,
  have x₄ := left_le W b d,
  have y₄ := right_le W b d,
  refine ⟨_,_,_,_,_,_,_,_,_,_,_⟩;
    linarith only [ac,ad,bc,bd,x₁,y₁,x₂,y₂,x₃,y₃,x₄,y₄]
end

lemma square_lower (safeW : safe tt W v) : 63/320 ≤ v :=
begin
  by_contra ht, have hv := lt_of_not_ge ht,
  have h : v < 1/5 := by linarith only [hv],
  have k := must_copy safeW h,
  have e := four_edges safeW h k,
  have cd := k.cd,
  have x₁ := e.ac₁, have y₁ := e.ac₂,
  have x₂ := e.ad₁, have y₂ := e.ad₂,
  have x₃ := e.bc₁, have y₃ := e.bc₂,
  have x₄ := e.bd₁, have y₄ := e.bd₂,
  unfold left at x₁ x₂ x₃ x₄,
  unfold right at cd y₁ y₂ y₃ y₄,
  rcases digit_options (W a a).2 with orient|orient,
  { have p := safeW (ff,ff) (or.inl (by simp)) 5 0 12 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at p,
    have q := safeW (tt,tt) (or.inr rfl) 0 5 3 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at q,
    linarith only [p,q,hv,k.aa,k.bb,k.cc,k.dd,e.bb,e.cc,e.dd,cd,orient,
      x₁,y₁,x₂,y₂,x₃,y₃,x₄,y₄] },
  { have p := safeW (ff,tt) (or.inl (by simp)) 5 0 3 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at p,
    have q := safeW (tt,ff) (or.inl (by simp)) 0 5 12 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    norm_num [regret,mix,value] at q,
    linarith only [p,q,hv,k.aa,k.bb,k.cc,k.dd,e.bb,e.cc,e.dd,cd,orient,
      x₁,y₁,x₂,y₂,x₃,y₃,x₄,y₄] }
end

end duo

end agnostic
end ds_audit
