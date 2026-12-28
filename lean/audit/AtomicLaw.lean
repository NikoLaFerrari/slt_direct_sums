/-
A law on a discrete type. We allow arbitrary sets of states or labels.
A kernel may temporarily lose mass in a pointwise limit. Giving it all
to one fixed output never decreases any correctness probability.
-/
import .FixedSample
import topology.algebra.infinite_sum.real

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

variables {Y Z : Type} {p : Y → ℝ} {a : Z → Y → ℝ}

def probability (p : Y → ℝ) : Prop := (∀ y, 0 ≤ p y) ∧ has_sum p 1
def channel (a : Z → Y → ℝ) : Prop := ∀ z, probability (a z)

def hit (y : Y) (u : Y) : ℝ := if u = y then 1 else 0

lemma point_prob (y : Y) : probability (hit y) :=
begin
  refine ⟨λ y',_,has_sum_ite_eq y 1⟩,
  unfold hit, split_ifs; norm_num
end

lemma prob_unit (hp : probability p) (y : Y) : p y ≤ 1 :=
le_has_sum hp.2 y (λ j _,hp.1 j)

lemma prob_cap (hp : probability p) (s : finset Y) : ∑ y in s,p y ≤ 1 :=
sum_le_has_sum s (λ y _,hp.1 y) hp.2

lemma prob_pos (hp : probability p) : ∃ y, 0 < p y :=
begin
  by_contra h,
  have g : p = λ _,0 :=
    funext (λ y, le_antisymm (not_lt.mp (λ e,h ⟨y,e⟩)) (hp.1 y)),
  rw [g] at hp,
  exact one_ne_zero (hp.2.unique has_sum_zero)
end

lemma finite_prob [fintype Y] (p : Y → ℝ) : probability p ↔ law p :=
and_congr iff.rfl ⟨λ h,(has_sum_fintype p).unique h,
  λ h,by rw [← h]; exact has_sum_fintype p⟩

lemma cap_sum {C : ℝ} (pos : ∀ y,0 ≤ p y)
    (bound : ∀ s : finset Y,∑ y in s,p y ≤ C) :
    ∃ b, has_sum p b ∧ b ≤ C :=
begin
  let g : finset Y → ℝ := λ s,∑ y in s,p y,
  have H : C ∈ upper_bounds (set.range g),
  { rintro x ⟨s,rfl⟩, exact bound s },
  have E := is_lub_cSup (set.range_nonempty g) (show bdd_above (set.range g),from ⟨C,H⟩),
  exact ⟨_,has_sum_of_is_lub_of_nonneg _ pos E,E.2 H⟩
end

lemma fill [nonempty Y] (pos : ∀ y,0 ≤ p y)
    (bound : ∀ s : finset Y,∑ y in s,p y ≤ 1) :
    ∃ b, probability b ∧ ∀ y,p y ≤ b y :=
begin
  obtain ⟨m,hm,hu⟩ := cap_sum pos bound,
  let c := classical.arbitrary Y,
  let b := λ y,p y + (1-m)*hit c y,
  have E : ∀ y,p y ≤ b y :=
    λ y,le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) ((point_prob c).1 y)),
  refine ⟨b,⟨λ y,(pos y).trans (E y),_⟩,E⟩,
  have hh : has_sum (λ y, (1-m)*hit c y) (1-m),
  { simp only [hit, mul_ite, mul_zero, mul_one],
    exact has_sum_ite_eq c (1-m) },
  have F := hm.add hh,
  rw [show m + (1-m) = 1, by ring] at F, exact F
end

lemma fill_rows [nonempty Y] (pos : ∀ z y,0 ≤ a z y)
    (cap : ∀ z (s : finset Y),∑ y in s,a z y ≤ 1) :
    ∃ b, channel b ∧ ∀ z y,a z y ≤ b z y :=
begin
  choose b hb h using λ z,fill (pos z) (cap z),
  exact ⟨b,hb,h⟩
end

end atomic
end ds_audit
