/-
A deterministic rule uses the first nonblank name and a fixed default name if both observations are blank.
-/
import .SymbolCode

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace symbol
open duo

variables {I : Type} [fintype H] {v : ℝ}

def use_first (i : H) : option H → option H → H
| (some j) _ := j
| none (some j) := j
| none none := i

lemma score (s : list I) (q : I → ℝ) (f : I → option H) (h : H) (b : ℝ)
  (w : H → ℝ) (hw : ∀ j, bin s q f (some j)=w j) :
  wt s q (λ i,wt s q (λ j,b + w (use_first h (f i) (f j)))) =
    (mass s q)^2*b + (mass s q+bin s q f none)*(∑ j,(w j)^2) + (bin s q f none)^2*w h :=
begin
  have E : wt s q (λ j,w (use_first h none (f j))) =
     bin s q f none*w h + ∑ j,(w j)^2,
  { rw [collect s q f (λ z,w (use_first h none z))], simp [use_first,hw,sq] },
  simp_rw [wt_add,wt_const],
  rw [collect s q f (λ z, wt s q (λ j,w (use_first h z (f j))))],
  have A : (∑ i : H,bin s q f (some i)*wt s q (λ j,w (use_first h (some i) (f j)))) =
      mass s q * (∑ i,(w i)^2),
  { rw [finset.mul_sum],
    apply finset.sum_congr rfl, intros i _, simp [use_first,hw,wt_const], ring },
  rw [A], dsimp only, rw [E], ring
end

def basic (T : H → X → Y) (h : H) : learner X Y :=
  λ z u,T (use_first h (index T z) (index T u))

def default_condition (d : H) (v : ℝ) :=
  ∀ (M t : ℝ) (w : H → ℝ), 0 ≤ t → t ≤ M → (∀ j,0 ≤ w j) →
   ∑ j,w j = M-t → ∀ i,
     M^2*w i - (M+t)*(∑ j,(w j)^2) - t^2*w d ≤ v*M^3

lemma default_upper (inj : function.injective T) (id : ∀ x, changes T x → identifying T x)
    (d : H) (g : default_condition d v) :
    guarantee2 T (basic T d) v :=
begin
  intros I z s q hq h,
  let f := λ i,index T (z i),
  let w := λ j,bin s q f (some j),
  let b := wt s q (λ k,const_hit T h (z k)),
  have eq : ∀ i j,wt s q (λ k,reward (basic T d (z i) (z j)) (z k)) =
    b+w (use_first d (f i) (f j)) := λ i j,expected inj id s q z h _,
  simp_rw [eq],
  rw [expected inj id s q z h h,score s q f d b w (λ _,rfl)],
  have nn : ∀ j,0 ≤ w j := λ _,bin_nn hq _,
  have hs : ∑ j,w j = mass s q-bin s q f none := combined s q f,
  have small : bin s q f none ≤ mass s q :=
    sub_nonneg.mp (hs ▸ (finset.sum_nonneg (λ j _,nn j))),
  have hh := g _ _ w (bin_nn hq _) small nn hs h,
  change (mass s q)^2*(b+w h) - ((mass s q)^2*b +
       (mass s q+bin s q f none)*(∑ j,(w j)^2)+(bin s q f none)^2*w d) ≤ v*(mass s q)^3,
  linarith only [hh]
end

lemma many_upper [nonempty H] (inj : function.injective T)
    (id : ∀ x,changes T x → identifying T x) (big : 3 ≤ n H) :
    ∃ F, guarantee2 T F (alpha (n H)) :=
begin
  let d : H := classical.choice (by apply_instance : nonempty H),
  refine ⟨_,default_upper inj id d _⟩,
  intros M t w ht sm nn hm i,
  exact (sub_le_self _ (mul_nonneg (sq_nonneg t) (nn d))).trans (shift w i hm ht sm big)
end

end symbol

end agnostic
end ds_audit
