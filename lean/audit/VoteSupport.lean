/-
Integrate the difference between the two rules over the exceptional words.
-/
import .VoteHybrid

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I Z : Type} [fintype I] [fintype Z]

lemma solo_sum (x : I → option Z) (f : (I → option Z) → ℝ)
    (h : x ≠ empty_word I Z → ¬alone x → f x=0) :
    f x = spike (empty_word I Z) x*f (empty_word I Z)+
      ∑ i : I, ∑ a : Z, spike (solo i a) x*f (solo i a) :=
begin
  by_cases e : x = empty_word I Z,
  { subst x, have E : ∀ (i : I) (a : Z),empty_word I Z ≠ solo i a := λ i a,ne.symm (solo_ne i a),
    simp [spike,E] },
  by_cases k : alone x,
  { obtain ⟨i,a,rfl⟩ := k,
    have E : ∀ j : I, (∑ b : Z,spike (solo j b) (solo i a)*f (solo j b)) =
       if i=j then f (solo i a) else 0,
    { intro j, by_cases jh : i=j,
      { subst j, simp [spike,solo_equal] },
      { simp [spike,solo_equal,jh] } },
    simp_rw [E], simp [spike,e] },
  { have E : ∀ i a,x≠solo i a := λ i a t,k ⟨i,a,t⟩,
    simp [spike,E,e,h e k] }
end

lemma solo_avg (p f : (I → option Z) → ℝ)
    (h : ∀ x,x ≠ empty_word I Z → ¬alone x → f x=0) :
    avg p f = p (empty_word I Z)*f (empty_word I Z)+∑ i : I, ∑ a : Z,p (solo i a)*f (solo i a) :=
begin
  have E : ∀ i : I, avg p (λ x, ∑ a : Z,spike (solo i a) x*f (solo i a)) =
      ∑ a : Z,p (solo i a)*f (solo i a),
  { intro i, rw [avg_sum (λ a x,spike (solo i a) x*f (solo i a))],
    exact sum_congr rfl (λ a _,by rw [avg_shift,point_weight]) },
  refine (avg_map _ _ (λ x,solo_sum x f (h x))).trans _,
  rw [avg_add,avg_shift,point_weight,avg_sum (λ i x,∑ a : Z,spike (solo i a) x*f (solo i a))],
  simp_rw [E]
end

variables [nonempty I] [nonempty Z]

lemma solo_fee (t d : ℝ) (w : Z → ℝ) (i : I) :
  (∑ a : Z, samples (marked t w) (solo i a) * benefit d w (solo i a)) =
   t^(fintype.card I-1) * (len Z * avg (samples (flat Z)) (credit w i)) :=
begin
  simp_rw [solo_chance,benefit_solo,mul_assoc],
  rw [←mul_sum, refresh_credit]
end

lemma benefit_avg (t d : ℝ) (w : Z → ℝ) (I : Type) [fintype I] [nonempty I] :
    avg (samples (marked t w)) (benefit d w : (I → option Z) → ℝ) =
     t^fintype.card I*(d-mean w) + t^(fintype.card I-1)*improvement I w :=
begin
  rw [solo_avg _ _ (λ x,benefit_zero d w)], dsimp only, rw [empty_chance,benefit_empty],
  simp_rw [solo_fee t d w,←mul_sum], refl
end

lemma hybrid_eq (t d : ℝ) (w : Z → ℝ) (I : Type) [fintype I] [nonempty I] :
  reward t d w (samples (flat Z)) (hybrid : (I → option Z) → (I → Z) → option Z) -
    full_mass I t w = t^fintype.card I*(d-mean w) + t^(fintype.card I-1)*improvement I w :=
begin
  rw [←benefit_avg],
  unfold reward full_mass, simp_rw [←avg_sub], refl
end

end mode

end agnostic
end ds_audit
