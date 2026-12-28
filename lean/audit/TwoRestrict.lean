/-
Necessity on arbitrary spaces. Restrict the law to representatives, and replace unused predictions by a valid bit.
-/
import .TwoDraw

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace duo
open tab

variables {sq : bool} {F : learner X Y} {v : ℝ}

def shadow (T : H → X → Y) (sq : bool) : Prop :=
  ∃ (x y : X) (p q r s : Y), p ≠ q ∧ r ≠ s ∧
   ∀ t, allowed sq t → ∃ h,
     T h x = (if t.1 then q else p) ∧ T h y = (if t.2 then s else r)

def four (x y : X) (p q r s : Y) : tab → X × Y
| a := (x,p)
| b := (x,q)
| c := (y,r)
| d := (y,s)
| _ := (x,p)

def weights (A B C D : ℝ) : tab → ℝ
| a := A
| b := B
| c := C
| d := D
| _ := 0

def symbols := [a,b,c,d]
lemma expand (f : tab → ℝ) (A B C D : ℝ) :
  wt symbols (weights A B C D) f = mix A B C D 0 f :=
by simp [symbols,wt_cons,wt_nil,weights,mix]; ring

def read_pair (x y : X) (q s : Y) (f : X → Y) : bits :=
   (if f x=q then tt else ff, if f y=s then tt else ff)

lemma half_score (f : X → Y) (x : X) {p q : Y} (different : p ≠ q)
   {A B : ℝ} (hA : 0 ≤ A) :
   A*reward f (x,p) + B*reward f (x,q) ≤ A+(B-A)*digit (if f x=q then tt else ff) :=
begin
  by_cases h : f x = q,
  { simp [reward,hit,h,ne.symm different] },
  by_cases h' : f x = p,
  { simp [reward,hit,h',different] },
  { simpa [reward,hit,h,h'] using hA }
end

lemma shrink (f : X → Y) (x y : X) {p q r s : Y} (l : p ≠ q) (e : r ≠ s)
  {A B C D : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
  wt symbols (weights A B C D) (λ i, reward f (four x y p q r s i)) ≤
    value A B C D (read_pair x y q s f) :=
begin
  rw [expand], simp [mix,four,value,read_pair],
  linarith only [@half_score X Y f x p q l A B hA,@half_score X Y f y r s e C D hC]
end

lemma direct_four (f : X → Y) (x y : X) {p q r s : Y} (l : p ≠ q) (e : r ≠ s)
  {A B C D : ℝ} {t : bits} (u : f x = if t.1 then q else p)
  (w : f y = if t.2 then s else r) :
  wt symbols (weights A B C D) (λ i,reward f (four x y p q r s i)) = value A B C D t :=
begin
  rw [expand],
  rcases t with ⟨i,j⟩,
  cases i; cases j; simp at u w;
    simp [four,value,reward,hit,u,w,l,e,ne.symm l,ne.symm e,mix]; ring
end

lemma restricted (sh : shadow T sq) (gu : guarantee2 T F v) :
   ∃ W, safe sq W v :=
begin
  obtain ⟨x,y,p,q,r,s,l,e,repr⟩ := sh,
  let z := four x y p q r s,
  let W : policy := λ i j,read_pair x y q s (F (z i) (z j)),
  use W,
  intros t ok A B C D hA hB hC hD,
  obtain ⟨h,u,w⟩ := repr t ok,
  have hw : ∀ i,0 ≤ weights A B C D i := by intro i; cases i; simp [weights,*],
  have G := gu tab z symbols _ hw h,
  have hm : mass symbols (weights A B C D) = A+B+C+D :=
    by unfold mass; rw [expand]; simp [mix],
  rw [hm,direct_four (T h) x y l e u w] at G,
  have inc : wt symbols (weights A B C D) (λ i, wt symbols (weights A B C D) (λ j,
     wt symbols (weights A B C D) (λ k,reward (F (z i) (z j)) (z k)))) ≤
     wt symbols (weights A B C D) (λ i, wt symbols (weights A B C D)
        (λ j,value A B C D (W i j))) :=
      wt_le _ hw (λ i,wt_le _ hw (λ j,shrink _ x y l e hA hC)),
  have better := le_trans (sub_le_sub_left inc ((A+B+C+D)^2 * value A B C D t)) G,
  simp_rw [expand] at better,
  unfold regret, rw [add_zero], exact better
end

end duo

end agnostic
end ds_audit
