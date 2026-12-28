/-
A common orientation on slots costs at least the reciprocal of d(m−1).
Changing the order of summation avoids all optimality assumptions.
-/
import .FirstTranspose

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace one
open uniform

variables {Z J I : Type} [fintype Z] [fintype J] [fintype I]
variables {p : Z → ℝ} {U V : Z → Prop} {R : Z → Z → Prop} {t : ℝ}

def slots (J I : Type) [fintype J] [fintype I] : ℝ :=
  (fintype.card J:ℝ)*((fintype.card I:ℝ)-1)

lemma big_value (U : Z → Prop) (p : Z → ℝ) (g : Z → I)
    (h : (fintype.card I:ℝ)*(2*t) < wt p U) :
    ∃ i : I,2*t ≤ wt p (λ z,U z ∧ g z = i) :=
begin
  by_contra x,
  have e := sum_le_sum (λ i (_ : i ∈ (univ : finset I)),
     le_of_not_ge (λ v,x ⟨i,v⟩) : ∀ i (_ : i ∈ (univ : finset I)),
       wt p (λ z,U z ∧ g z=i) ≤ 2*t),
  rw [← fibers p U g] at e, dsimp only at e, rw [sum_const,card_univ,nsmul_eq_mul] at e,
  exact (not_lt.mpr e) h
end

lemma slot_charge (hp : ∀ z,0 ≤ p z) (slot : Z → J) (word : Z → J → I)
    (f : ∀ z,U z → ∀ u,U u → word u (slot z)=word z (slot z) → R u z)
    (h : (fintype.card I:ℝ)*(2*t) < wt p U) (j : J) :
    wt (credit p (reverse R U) t) (λ z,U z ∧ slot z=j) ≤
      ((fintype.card I:ℝ)-1)*t^2 :=
begin
  obtain ⟨i,e⟩ := big_value U p (λ z,word z j) h,
  let B := λ k : I, λ z,(U z ∧ slot z=j) ∧ word z j=k,
  have zero : wt (credit p (reverse R U) t) (B i) ≤ 0,
  { refine expensive hp (λ z a,e.trans (wt_mono hp (λ u b,⟨b.1,_⟩))),
    exact f z a.1.1 u b.1 (by {rw [a.1.2,a.2],exact b.2}) },
  have cap : ∀ k,wt (credit p (reverse R U) t) (B k) ≤ t^2,
  { intro k,refine clique hp (λ z a u b,⟨b.1.1,_⟩),
    exact f z a.1.1 u b.1.1 (by rw [a.1.2,a.2,b.2]) },
  have e' : (∑ k : I,(if k=i then 0 else t^2)) = ((fintype.card I:ℝ)-1)*t^2,
  { have E : (∑ k : I,(t^2 - if k=i then t^2 else 0)) = ((fintype.card I:ℝ)-1)*t^2,
    { rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',if_pos (mem_univ i)],ring },
    rw [← E],refine sum_congr rfl (λ k _,_),by_cases b : k=i;simp [b] },
  rw [fibers _ _ (λ z,word z j),← e'],refine sum_le_sum (λ k _,_),
  by_cases b : k=i,
  { subst k,rw [if_pos rfl], exact zero },
  { rw [if_neg b],exact cap k }
end

lemma one_sign (hp : ∀ z,0 ≤ p z) (ht : 0 ≤ t) (slot : Z → J) (word : Z → J → I)
    (f : ∀ z,U z → ∀ u,U u → word u (slot z)=word z (slot z) → R u z)
    (h : 4*(fintype.card I:ℝ) ≤ slots J I) :
    wt (credit p R t) U ≤ slots J I*t^2 :=
begin
  rcases le_or_gt (wt p U) ((fintype.card I:ℝ)*(2*t)) with a|a,
  { refine (small hp U R t).trans _,
    linarith only [mul_le_mul_of_nonneg_left a (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht),
      mul_le_mul_of_nonneg_right h (sq_nonneg t)] },
  refine (transpose hp R U t).trans _,
  rw [fibers _ U slot],
  have e : (∑ j : J,((fintype.card I:ℝ)-1)*t^2)=slots J I*t^2 :=
    by { rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc],refl },
  rw [← e],refine sum_le_sum _,intros j hj,exact slot_charge hp slot word f a j
end

end one
end ds_audit
