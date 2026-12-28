/-
Compare the ordered rule to the two fixed defaults. A repeated invalid observation can be charged only in terms of its own probability.
-/
import .SymbolCoin

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace symbol
open duo

variables {I : Type} [fintype H] {s : list I} {q : I → ℝ} {z : I → X × Y}

lemma transpose (s r : list I) (q : I → ℝ) (f : I → I → ℝ) :
   wt s q (λ i,wt r q (λ j,f i j)) = wt r q (λ j,wt s q (λ i,f i j)) :=
begin
  induction s with i s ih,
  { simp [wt_nil,wt_const] },
  simp_rw [wt_cons,wt_add,wt_scale,ih]
end

lemma charge_one (T : H → X → Y) (s : list I) (q : I → ℝ) (z : I → X × Y)
   (S : ℝ) (p : X × Y) :
  wt s q (λ k,charge T s q z S p (z k)) ≤ S^2/8*(if index T p=none then 1 else 0) :=
begin
  by_cases e : index T p=none,
  { have E : ∀ k,charge T s q z S p (z k) =
        (S-2*bill s q z p)*(if z k=p then 1 else 0),
    { intro k, by_cases eq : z k=p; simp [charge,e,eq] },
    simp_rw [E,wt_scale],
    rw [if_pos e,mul_one],
    change (S-2*bill s q z p)*bill s q z p ≤ S^2/8,
    linarith only [sq_nonneg (S-4*bill s q z p)] },
  { simp [charge,e,wt_const] }
end

def payoff (s : list I) (q : I → ℝ) (z : I → X × Y) (F : learner X Y) :=
  wt s q (λ i,wt s q (λ j,test s q z (F (z i) (z j))))

lemma total_compare (hq : ∀ i,0 ≤ q i) (T : H → X → Y)
    (i j : H) (S : ℝ) (win : test s q z (T i) + test s q z (T j)=S) :
  payoff s q z (basic T i) + payoff s q z (basic T j) ≤
  2*payoff s q z (improve T i j) + S^2/8 * bin s q (λ k,index T (z k)) none :=
begin
  have C : wt s q (λ k, wt s q (λ l,charge T s q z S (z k) (z l))) ≤
        wt s q (λ k,S^2/8*(if index T (z k)=none then 1 else 0)) :=
     wt_le s hq (λ k,charge_one T s q z S (z k)),
  rw [wt_scale] at C,
  have g : wt s q (λ k,wt s q (λ l,
          test s q z (basic T i (z k) (z l)) + test s q z (basic T j (z l) (z k)))) ≤
         wt s q (λ k,wt s q (λ l,test s q z (improve T i j (z k) (z l)) +
          test s q z (improve T i j (z l) (z k)) + charge T s q z S (z k) (z l))) :=
      wt_le s hq (λ k,wt_le s hq (λ l, two_orders hq T i j S win (z k) (z l))),
  simp_rw [wt_add] at g,
  have swap : ∀ F : learner X Y,wt s q (λ k,wt s q (λ l,test s q z (F (z l) (z k)))) =
        wt s q (λ k,wt s q (λ l,test s q z (F (z k) (z l)))) :=
    λ F,(transpose s s q (λ k l,test s q z (F (z k) (z l)))).symm,
  rw [swap (basic T j),swap (improve T i j)] at g,
  unfold payoff bin, linarith only [g,C]
end

lemma ordinary_score (inj : function.injective T) (id : ∀ x,identifying T x)
    (all : ∀ x, changes T x) (h : H) (s : list I) (q : I → ℝ) (z : I → X × Y) :
  test s q z (T h) = bin s q (λ k,index T (z k)) (some h) :=
begin
  unfold test, rw [expected inj (λ x _,id x) s q z h h],
  simp [const_hit,all,wt_const]
end

lemma ordinary_payoff (inj : function.injective T) (id : ∀ x,identifying T x)
    (all : ∀ x, changes T x) (h : H) (s : list I) (q : I → ℝ) (z : I → X × Y)
    (t : ℝ) (w : H → ℝ)
    (ht : bin s q (λ k,index T (z k)) none=t)
    (hw : ∀ j, bin s q (λ k,index T (z k)) (some j)=w j) :
  payoff s q z (basic T h) = (mass s q+t)*(∑ j,(w j)^2)+t^2*w h :=
begin
  have E := score s q (λ k,index T (z k)) h 0 w hw,
  simp only [zero_add,mul_zero,ht] at E,
  unfold payoff basic, simp_rw [λ h,ordinary_score inj id all h s q z,hw],
  exact E
end

end symbol

end agnostic
end ds_audit
