/-
Reduce each observation to a valid concept name or one blank. A choice of the same label at a constant input cancels in every comparison.
-/
import .SymbolShift

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace symbol
open duo

variables {I : Type} {s : list I} {q : I → ℝ} {f : I → option H}

def index (T : H → X → Y) (z : X × Y) : option H :=
  if p : changes T z.1 ∧ matched T z then some (classical.some p.2) else none

def bin (s : list I) (q : I → ℝ) (f : I → option H) (i : option H) :=
   wt s q (λ k,if f k=i then 1 else 0)

lemma bin_nn (h : ∀ i,0 ≤ q i) (j : option H) : 0 ≤ bin s q f j :=
wt_nn s h (λ i,by split_ifs; norm_num)

lemma indexed (inj : function.injective T) (id : ∀ x, changes T x → identifying T x)
    (h : H) (z : X × Y) :
    index T z = some h ↔ changes T z.1 ∧ T h z.1=z.2 :=
begin
  unfold index, split_ifs with k,
  { have win : T (classical.some k.2) z.1 = z.2 := classical.some_spec k.2,
    split,
    { intro hk, exact ⟨k.1,hk ▸ win⟩ },
    { rintro ⟨_,e⟩, exact inj (id z.1 k.1 _ _ (win.trans e.symm)) } },
  { exact iff_of_false (λ hf,hf) (λ w,k ⟨w.1,h,w.2⟩) }
end

lemma reward_code (inj : function.injective T) (id : ∀ x, changes T x → identifying T x)
    (h j : H) (z : X × Y) :
    reward (T j) z = const_hit T h z + (if index T z=some j then 1 else 0) :=
begin
  rw [if_congr (indexed inj id j z) rfl rfl],
  by_cases hz : changes T z.1,
  { by_cases e : T j z.1=z.2; simp [const_hit,reward,hit,hz,e] },
  { have he : T h z.1 = T j z.1 := by_contradiction (λ bad,hz ⟨h,j,bad⟩),
    simp [const_hit,reward,hit,hz,he] }
end
lemma expected (inj : function.injective T) (id : ∀ x, changes T x → identifying T x)
    (s : list I) (q : I → ℝ) (z : I → X × Y) (h j : H) :
    wt s q (λ k,reward (T j) (z k)) =
    wt s q (λ k,const_hit T h (z k)) + bin s q (λ k,index T (z k)) (some j) :=
by simp_rw [λ k,reward_code inj id h j (z k),wt_add]; refl

variables [fintype H]

lemma collect (s : list I) (q : I → ℝ) (f : I → option H) (g : option H → ℝ) :
   wt s q (λ i,g (f i)) = bin s q f none*g none +
     ∑ j : H,bin s q f (some j)*g (some j) :=
begin
  unfold bin, induction s with i s ih,
  { simp [wt_nil] },
  { simp only [wt_cons,ih,add_mul,finset.sum_add_distrib],
    cases eq : f i with h,
    { simp, ring },
    { simp [mul_ite,ite_mul], ring } }
end

lemma combined (s : list I) (q : I → ℝ) (f : I → option H) :
   ∑ j : H,bin s q f (some j) = mass s q - bin s q f none :=
begin
  have hh := collect s q f (λ _, 1),
  simp only [mul_one] at hh, unfold mass, linarith only [hh]
end

end symbol

end agnostic
end ds_audit
