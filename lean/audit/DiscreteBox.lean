/-
Discrete probability laws and finite boxes of i.i.d. words. The index type
need not have a specified enumeration.
-/
import .CurveGame
import topology.algebra.infinite_sum.real

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve

open filter
local attribute [-instance] fin.decidable_eq decidable_eq_of_subsingleton

variables {I : Type} {p : I → ℝ} {d : ℕ}

def discrete (p : I → ℝ) : Prop := (∀ i,0 ≤ p i) ∧ has_sum p 1

def weight (p : I → ℝ) (x : fin d → I) := ∏ i,p (x i)

def box (d : ℕ) (s : finset I) : finset (fin d → I) :=
  fintype.pi_finset (λ _,s)

lemma sum_box (s : finset I) (f : (fin d → I) → ℝ) :
   (∑ x in box d s,f x) = ∑ x : fin d → ↥s,f (λ j,(x j).val) :=
begin
  symmetry,
  apply sum_bij (λ (x : fin d → ↥s) hx j, (x j).val),
  { intros x hx, exact fintype.mem_pi_finset.mpr (λ i,(x i).property) },
  { intros, refl },
  { intros x y hx hy g,
    exact funext (λ i,subtype.val_injective (congr_fun g i)) },
  { intros y hy, have h : ∀ i, y i ∈ s := fintype.mem_pi_finset.mp hy,
    exact ⟨λ i,⟨y i,h i⟩,mem_univ _,rfl⟩ }
end

lemma weight_box (d : ℕ) (s : finset I) (p : I → ℝ) :
    ∑ x in box d s,weight p x = (∑ i in s,p i)^d :=
begin
  rw [sum_box],
  have E := separate (λ (_ : fin d) (i : ↥s),p (i : I)),
  have J : (∑ i : ↥s,p (i : I)) = ∑ i in s,p i := sum_finset_coe p s,
  simp_rw [J,fin.prod_const] at E,
  exact E
end

lemma box_covers (u : finset (fin d → I)) :
    ∃ a : finset I,∀ s : finset I,a ⊆ s → u ⊆ box d s :=
begin
  refine ⟨u.bUnion (λ x,univ.image x),_⟩,
  intros s h x hx,
  exact fintype.mem_pi_finset.mpr
    (λ i,h (mem_bUnion.mpr ⟨x,hx,mem_image_of_mem x (mem_univ i)⟩))
end

lemma cofinal_boxes (d : ℕ) (I : Type) :
   tendsto (box d : finset I → finset (fin d → I)) at_top at_top :=
  tendsto_at_top.mpr (λ u,eventually_at_top.mpr (box_covers u))

lemma box_limit {f : (fin d → I) → ℝ} {L : ℝ} (h : has_sum f L) :
   tendsto (λ s,∑ x in box d s,f x) at_top (nhds L) :=
begin
  unfold has_sum at h, have g := h.comp (cofinal_boxes d I), exact g
end

end curve

end agnostic
end ds_audit
