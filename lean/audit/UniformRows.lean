/-
Q2. A finite law on arbitrary labelled rows. F z j states the correctness
of column j on observation z. The one-draw supremum can pick its column
after seeing z. We first allow any such selector, including ties.
-/
import .UniformMass

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace uniform

variables {Z J : Type} [fintype Z] [fintype J]

def mass (q : Z → ℝ) (F : Z → J → Prop) (j : J) : ℝ :=
  ∑ z, if F z j then q z else 0

def deviation (q : Z → ℝ) (F : Z → J → Prop) (z : Z) (j : J) : ℝ :=
  |(if F z j then (1:ℝ) else 0) - mass q F j|

def chosen (q : Z → ℝ) (F : Z → J → Prop) (s : Z → J) : ℝ :=
  ∑ z,q z * deviation q F z (s z)

def oriented (q : Z → ℝ) (F : Z → J → Prop) (z : Z) (j : J) : Prop :=
  if mass q F j ≤ 1/2 then F z j else ¬ F z j

variables {q : Z → ℝ} {F : Z → J → Prop}

lemma mass_nn (hq : law q) (F : Z → J → Prop) (j : J) : 0 ≤ mass q F j :=
begin
  refine sum_nonneg (λ z _,_),
  split_ifs, exact hq.1 _,exact le_rfl
end

lemma orientation (hq : law q) (F : Z → J → Prop) (j : J) :
  mass q (oriented q F) j ≤ 1/2 ∧
  ∀ z, deviation q (oriented q F) z j = deviation q F z j :=
begin
  by_cases h : mass q F j ≤ 1/2,
  { have hm : mass q (oriented q F) j = mass q F j,
    { unfold mass,
      apply sum_congr rfl, intros z hz, simp only [oriented,if_pos h] },
    exact ⟨le_trans (le_of_eq hm) h, λ z, by { unfold deviation, rw [hm], simp only [oriented,if_pos h] }⟩ },
  have hm : mass q (oriented q F) j = 1-mass q F j,
  { unfold mass, rw [← hq.2,← sum_sub_distrib],
    apply sum_congr rfl, intros z hz,
    simp only [oriented,if_neg h]; by_cases v : F z j; simp [v] },
  refine ⟨by linarith,λ z,_⟩,
  have hs : (if oriented q F z j then (1:ℝ) else 0) = 1-(if F z j then 1 else 0) :=
    by { simp only [oriented,if_neg h]; by_cases v : F z j; simp [v] },
  unfold deviation, rw [hm,hs,sub_sub_sub_cancel_left,abs_sub_comm]
end

def allocation (q : Z → ℝ) (F : Z → J → Prop) (s : Z → J) (j : J) : ℝ :=
  ∑ z, if s z = j ∧ F z j then q z else 0

lemma allocated (hq : law q) (F : Z → J → Prop) (s : Z → J) (j : J) :
  0 ≤ allocation q F s j ∧ allocation q F s j ≤ mass q F j :=
begin
  unfold allocation mass,
  split,
  { refine sum_nonneg (λ z _,_), split_ifs, exact hq.1 _, exact le_rfl },
  { refine sum_le_sum (λ z _, _),
    by_cases v : F z j; by_cases u : s z = j; simp [u,v,hq.1 z] }
end

lemma sum_allocation (q : Z → ℝ) (F : Z → J → Prop) (s : Z → J) (b : J → ℝ) :
  (∑ j, allocation q F s j * b j) =
    ∑ z, if F z (s z) then q z * b (s z) else 0 :=
begin
  unfold allocation, simp_rw [sum_mul], rw [sum_comm],
  refine sum_congr rfl (λ z _, _),
  rw [sum_eq_single (s z)],
  { by_cases v : F z (s z); simp [v] },
  { intros j _ hne, simp [ne.symm hne] },
  { simp }
end

lemma unassigned (hq : law q) (F : Z → J → Prop) (s : Z → J) :
  0 ≤ 1 - ∑ j,allocation q F s j :=
begin
  have he := sum_allocation q F s (λ j,1),
  simp only [mul_one] at he,
  rw [he,← hq.2],
  refine sub_nonneg.mpr _, apply sum_le_sum,
  intros z hz, split_ifs, exact le_rfl, exact hq.1 _
end

lemma deficit (hq : law q) (s : Z → J) (j : J)
  (hj : mass q F j ≤ 1/2) (hm : ∀ i,mass q F i ≤ mass q F j) :
  (∑ i,allocation q F s i * mass q F i) +
    (1-∑ i,allocation q F s i)*(1-mass q F j) ≤ 1-chosen q F s :=
begin
  have he := sum_allocation q F s (λ _, 1),
  simp only [mul_one] at he,
  have H : ∀ a : ℝ, 1-a = (∑ z, q z)-a := λ a, by rw [hq.2],
  rw [H (∑ i,allocation q F s i),H (chosen q F s),sum_allocation q F s (mass q F), he],
  unfold chosen,
  rw [← sum_sub_distrib,sum_mul,← sum_add_distrib,← sum_sub_distrib],
  refine sum_le_sum (λ z _, _),
  have hu := hm (s z),
  have hn := mass_nn hq F (s z),
  by_cases v : F z (s z),
  { simp only [deviation,if_pos v,sub_self,zero_mul,add_zero,abs_of_nonneg
      (show 0 ≤ 1-mass q F (s z), by linarith)], exact le_of_eq (by ring) },
  { simp only [deviation,if_neg v,zero_sub,abs_neg,abs_of_nonneg hn,zero_add,sub_zero],
    linarith only [mul_le_mul_of_nonneg_left hu (hq.1 z)] }
end

theorem selector_bound (hq : law q) (F : Z → J → Prop) (s : Z → J)
  (hn : 2 ≤ fintype.card J) : chosen q F s ≤ cap (fintype.card J) :=
begin
  let G := oriented q F,
  haveI : nonempty J := fintype.card_pos_iff.mp (by linarith),
  have he : chosen q G s = chosen q F s :=
    sum_congr rfl (λ z _,congr_arg (λ a,q z*a) ((orientation hq F (s z)).2 z)),
  obtain ⟨j,_,hj⟩ := exists_max_image univ (mass q G) univ_nonempty,
  have h := allocation_bound j rfl (unassigned hq G s)
    (λ i, (allocated hq G s i).1) (λ i, (allocated hq G s i).2) (orientation hq F j).1 hn,
  have v := h.trans (deficit hq s j (orientation hq F j).1 (λ i,hj i (mem_univ i))),
  rw [← he], linarith only [v]
end

end uniform
end ds_audit
