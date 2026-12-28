/-
Pass between actual decision rules and those on a finite subexperiment.
Any probability on unused outputs can be returned to an available output.
-/
import .AtomicLaw

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

variables {Y Z V R : Type} [fintype V] {i : V → Y} {j : R → Z}
open function

lemma probability_extend (hi : injective i) {p : V → ℝ} (hp : law p) :
    probability (extend i p (λ _,0)) :=
begin
  split,
  { intro y, by_cases h : ∃ v,i v = y,
    { obtain ⟨v,rfl⟩ := h,
      rw [hi.extend_apply], exact hp.1 v },
    { rw [extend_apply' _ _ _ h] } },
  { have h : ∀ y, y ∉ set.range i → extend i p (λ _,0) y = 0 :=
      λ y hy,extend_apply' _ _ _ hy,
    apply (hi.has_sum_iff h).mp, rw [extend_comp hi], exact ((finite_prob p).mpr hp).2 }
end

lemma lift_rule [nonempty R] (hi : injective i) (hj : injective j)
    {p : R → V → ℝ} (hp : ∀ r,law (p r)) :
    ∃ a : Z → Y → ℝ,channel a ∧ ∀ r v,a (j r) (i v) = p r v :=
begin
  refine ⟨λ z,extend i (p (inv_fun j z)) (λ _,0),
    λ z,probability_extend hi (hp _),_⟩,
  intros r v, rw [hi.extend_apply,left_inverse_inv_fun hj r]
end

lemma lift_action [nonempty R] (hi : injective i) (hj : injective j) (b : R → V) :
    ∃ a : Z → Y, ∀ r v,hit (a (j r)) (i v) = point (b r) v :=
begin
  refine ⟨λ z,i (b (inv_fun j z)),_⟩, intros r v,
  rw [left_inverse_inv_fun hj r],
  simp only [hit, point, hi.eq_iff]
end

lemma restrict_rule [nonempty V] (hi : injective i) (j : R → Z)
    {a : Z → Y → ℝ} (ha : channel a) :
    ∃ p : R → V → ℝ,(∀ r,law (p r)) ∧ ∀ r v,a (j r) (i v) ≤ p r v :=
begin
  have E : ∀ r (s : finset V),∑ v in s,a (j r) (i v) ≤ 1,
  { intros r s,
    have b := prob_cap (ha (j r)) (s.map ⟨i,hi⟩),
    rw [sum_map] at b, exact b },
  obtain ⟨p,hp,H⟩ := @fill_rows V R (λ r v,a (j r) (i v)) _ (λ r v,(ha (j r)).1 (i v)) E,
  exact ⟨p,λ r,(finite_prob _).mp (hp r),H⟩
end

end atomic
end ds_audit
