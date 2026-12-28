/-
Changing the order of the two row sums. On a chain each pair
of rows contributes in at least one of the two orders.
-/
import .FirstCredit

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace one
open uniform

variables {Z J : Type} [fintype Z] [fintype J]
variables {p : Z → ℝ} {U V : Z → Prop} {R : Z → Z → Prop} {t : ℝ}

def reverse (R : Z → Z → Prop) (U : Z → Prop) (z u : Z) := U u ∧ R u z

def both (p : Z → ℝ) (U : Z → Prop) (R : Z → Z → Prop) (z u : Z) :=
  if U z ∧ U u ∧ R z u then p z * p u else 0

lemma transpose (hp : ∀ z,0 ≤ p z) (R : Z → Z → Prop) (U : Z → Prop) (t : ℝ) :
    wt (credit p R t) U ≤ wt (credit p (reverse R U) t) U :=
begin
  have one : ∀ z, (if U z then p z * wt p (R z) else 0) ≥ ∑ u,both p U R z u,
  { intro z, by_cases a : U z,
    { rw [if_pos a,wt,mul_sum],refine sum_le_sum (λ u _,_),
      by_cases b : R z u;by_cases c : U u;simp [a,b,c,both,mul_nonneg (hp z) (hp u)] },
    { simp [a,both] } },
  have two : ∀ u, (if U u then p u * wt p (reverse R U u) else 0) =
      ∑ z,both p U R z u,
  { intro u,by_cases a : U u,
    { rw [if_pos a,wt,mul_sum],refine sum_congr rfl (λ z _,_),
      by_cases b : R z u;by_cases c : U z;simp [both,reverse,a,b,c,mul_comm] },
    { simp [a,both] } },
  have e : (∑ u,if U u then p u * wt p (reverse R U u) else 0) ≤
      ∑ z,if U z then p z * wt p (R z) else 0,
  { simp_rw [two],rw [sum_comm],exact sum_le_sum (λ z _,one z) },
  have ident : ∀ G,wt (credit p G t) U =
      (∑ z,if U z then p z*(2*t) else 0)-(∑ z,if U z then p z * wt p (G z) else 0),
  { intro G,rw [← sum_sub_distrib],refine sum_congr rfl (λ z _,_),
    by_cases a : U z;simp [a,credit,mul_sub] },
  rw [ident,ident],exact sub_le_sub_left e _
end

lemma chain (hp : ∀ z,0 ≤ p z) (h : ∀ z,U z → ∀ u,U u → R z u ∨ R u z) :
    wt (credit p R t) U ≤ 2*t^2 :=
begin
  have e : wt (credit p R t) U + wt (credit p (reverse R U) t) U ≤
      wt p U * (4*t-wt p U),
  { unfold wt,rw [←sum_add_distrib,sum_mul],refine sum_le_sum (λ z _,_),
    by_cases a : U z,
    { have l : wt p U ≤ wt p (R z) + wt p (reverse R U z),
      { unfold wt,rw [←sum_add_distrib],refine sum_le_sum (λ u _,_),
        by_cases b : U u,
        { rcases h z a u b with g|g;simp [b,g,reverse];split_ifs;linarith only [hp u] },
        { by_cases g : R z u;simp [b,g,reverse,hp u] } },
      simp only [a,if_true,credit],
      change _ ≤ p z*(4*t-wt p U),linarith only [mul_le_mul_of_nonneg_left l (hp z)] },
    { simp [a] } },
  linarith only [e,transpose hp R U t,sq_nonneg (wt p U-2*t)]
end

lemma grouped_chains (hp : ∀ z,0 ≤ p z) (f : Z → J)
    (h : ∀ z,U z → ∀ u,U u → f z=f u → R z u ∨ R u z) :
    wt (credit p R t) U ≤ (fintype.card J:ℝ)*(2*t^2) :=
begin
  rw [fibers _ U f],
  have e : (∑ j : J,2*t^2) = (fintype.card J:ℝ)*(2*t^2) :=
    by rw [sum_const,card_univ,nsmul_eq_mul],
  rw [←e],
  exact sum_le_sum (λ j _,chain hp (λ z a u b,h z a.1 u b.1 (a.2.trans b.2.symm)))
end

end one
end ds_audit
