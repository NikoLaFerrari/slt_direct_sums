/-
One biased label is chosen uniformly. For two observations, copying the first maximizes average success under this prior.
-/
import .TwoDraw
import .AgnosticRisk

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace symbol
open duo

variables [fintype Z] [nonempty Z]

def n (Z : Type) [fintype Z] := (fintype.card Z : ℝ)
lemma npos (Z : Type) [fintype Z] [nonempty Z] : 0 < n Z :=
by unfold n; exact_mod_cast (fintype.card_pos_iff.mpr (by apply_instance : nonempty Z))

def tilt (h i : Z) := 1 + (if h = i then n Z else 0)

lemma tpos (h i : Z) : 1 ≤ tilt h i :=
by unfold tilt; split_ifs; linarith only [npos Z]
lemma tnonneg (h i : Z) : 0 ≤ tilt h i := zero_le_one.trans (tpos _ _)
lemma ttop (h : Z) : tilt h h = 1+n Z := by simp [tilt]
lemma tle (h i : Z) : tilt h i ≤ 1 + n Z :=
by unfold tilt; split_ifs; linarith only [npos Z]

lemma total (h : Z) : ∑ i, tilt h i = 2*n Z :=
begin
  simp [tilt,finset.sum_add_distrib,n,fintype.card], ring
end
lemma second (h : Z) : ∑ i, (tilt h i)^2 = (n Z)^2 + 3*n Z :=
begin
  have E : ∀ i, (tilt h i)^2 = 1+(if h=i then (n Z)^2+2*n Z else 0),
  { intro i, unfold tilt, split_ifs; ring },
  simp_rw [E],
  simp [finset.sum_add_distrib,n,fintype.card], ring
end

lemma post (i j k : Z) : tilt k i * tilt k j ≤ tilt i i * tilt i j :=
begin
  by_cases e : k=i,
  { rw [e] },
  rw [show tilt k i=1, by simp [tilt,e], one_mul,ttop],
  exact (tle k j).trans (le_mul_of_one_le_right (by linarith only [npos Z]) (tpos _ _))
end
lemma prior (i j k : Z) :
  ∑ h, tilt h i * tilt h j * tilt h k ≤ ∑ h, tilt h i * tilt h j * tilt h i :=
begin
  have E : ∀ a, ∑ h, tilt h i * tilt h j * tilt h a =
      (∑ h, tilt h i * tilt h j) + tilt a i * tilt a j * n Z,
  { intro a,
    have D : ∀ h, tilt h i * tilt h j * tilt h a =
        tilt h i * tilt h j + (if h=a then tilt a i * tilt a j * n Z else 0),
    { intro h, by_cases e : h=a,
      { simp [e,ttop], ring },
      { simp [tilt,e] } },
    simp_rw [D],
    simp [finset.sum_add_distrib] },
  rw [E k,E i],
  exact add_le_add_left (mul_le_mul_of_nonneg_right (post i j k) (npos Z).le) _
end

variables (x : X) (label : Z → Y)
def benefit (x : X) (label : Z → Y) (h : Z) (f : X → Y) :=
  ∑ i,tilt h i * reward f (x,label i)
lemma named (inj : function.injective label) (h k : Z)
  (f : X → Y) (eq : f x = label k) :
    benefit x label h f = tilt h k :=
begin
  unfold benefit,
  simp [reward,hit,eq,inj.eq_iff]
end

lemma posterior (inj : function.injective label) (i j : Z) (f : X → Y) :
  ∑ h,tilt h i * (tilt h j * benefit x label h f) ≤
    ∑ h,tilt h i * (tilt h j * tilt h i) :=
begin
  by_cases e : ∃ k,f x = label k,
  { obtain ⟨k,hk⟩ := e,
    simp_rw [λ h, named x label inj h k f hk, ← mul_assoc],
    exact prior i j k },
  have hf : ∀ h, benefit x label h f=0,
  { have miss : ∀ k, f x ≠ label k := λ k v,e ⟨k,v⟩,
    simp [benefit,reward,hit,miss] },
  refine finset.sum_le_sum (λ h _,_),
  simp only [hf,mul_zero],
  exact mul_nonneg (tnonneg h i) (mul_nonneg (tnonneg h j) (tnonneg h i))
end

end symbol

end agnostic
end ds_audit
