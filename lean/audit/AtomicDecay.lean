/-
A quantitative rate uniform over targets and task counts. The two-input
test gives strict geometric decay whenever the support is nontrivial.
-/
import .AtomicPair

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

variables {N I X : Type} [fintype N] [fintype I] {p : X → ℝ}

lemma change_positions (hp : probability p) (e : N ≃ I) : kappa N p = kappa I p :=
begin
  refine tendsto_nhds_unique (full_kappa N hp) ((full_kappa I hp).congr' _),
  exact eventually_of_forall (λ s,same_average e.symm (condition p s))
end

lemma split_kappa (N I : Type) [fintype N] [fintype I] (hp : probability p) :
    kappa (N ⊕ I) p ≤ kappa N p * kappa I p :=
begin
  refine le_of_tendsto_of_tendsto (full_kappa (N ⊕ I) hp)
    ((full_kappa N hp).mul (full_kappa I hp)) _,
  have T : tendsto (mass p) at_top (nhds 1) := hp.2,
  exact (T.eventually (lt_mem_nhds zero_lt_one)).mono
    (λ s hs,split_average N I (conditional_law hp hs))
end

lemma geometric_fin (hp : probability p) (n : ℕ) :
    kappa (fin n) p ≤ kappa bool p ^ (n/2) :=
begin
  induction n using nat.two_step_induction with n h _,
  { simpa using (kappa_range (fin 0) hp).2 },
  { simpa using (kappa_range (fin 1) hp).2 },
  have e : fin (n+2) ≃ (fin n ⊕ bool) := fintype.equiv_of_card_eq (by simp),
  have E := (change_positions hp e).trans_le (split_kappa (fin n) bool hp),
  refine E.trans _,
  rw [nat.add_div_right n (show 0<2,by norm_num),pow_succ,mul_comm (kappa bool p)],
  exact mul_le_mul_of_nonneg_right h (kappa_range bool hp).1
end

lemma geometric (N : Type) [fintype N] (hp : probability p) :
    kappa N p ≤ ((1+collision p)/2)^(fintype.card N/2) :=
begin
  rw [←pair_kappa hp],
  exact (change_positions hp (fintype.equiv_fin N)).trans_le (geometric_fin hp _)
end

lemma strict_collision (hp : probability p) {x y : X} (hx : 0 < p x) (hy : 0 < p y)
    (hne : x ≠ y) : (1+collision p)/2 < 1 :=
begin
  have E := prob_cap hp {x,y},
  rw [sum_insert (by simpa using hne : x ∉ ({y} : finset X)),sum_singleton] at E,
  have G := hp.2.sub (sum_squares hp),
  have F := le_has_sum G x (λ i _,sub_nonneg.mpr (by dsimp only; rw [sq];
    exact mul_le_of_le_one_right (hp.1 i) (prob_unit hp i))),
  have k : p x < 1 := by linarith,
  have h : p x^2 < p x := by rw [sq]; exact mul_lt_of_lt_one_right hx k,
  dsimp only at F,
  linarith
end

end atomic
end ds_audit
