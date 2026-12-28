/-
Accounting for the change in the projection cost of each target.
-/
import .ProjectionPath

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

variables {α : Type*} [decidable_eq α]
variables {A F : finset (finset α)} {N R Q T x y I : finset α}
variables {a b d K m s t : ℕ}

lemma cost_add (hn : T ⊆ N) (hx : x ∈ A) (he : x ∪ y = T)
  (hy : y ∈ choices F N R) (hbest : cost A F N R T = card (T \ y))
  (hi : I ⊆ x \ y) (hex : expanded F (R ∪ Q) (y ∪ I)) :
  cost A F N (R ∪ Q) T + I.card ≤ cost A F N R T :=
begin
  have ht : I ⊆ T \ y,
  { intros i h, obtain ⟨hl,hr⟩ := mem_sdiff.mp (hi h),
    exact mem_sdiff.mpr ⟨he ▸ mem_union.mpr (or.inl hl),hr⟩ },
  have hu : x ∪ (y ∪ I) = T,
  { rw [←union_assoc,he],
    exact union_eq_left_iff_subset.mpr (subset.trans ht (sdiff_subset _ _)) },
  have he' : y ∪ I ⊆ N :=
    subset.trans (subset_union_right x _) (by rwa [hu]),
  have hm : y ∪ I ∈ feasible A F N (R ∪ Q) T :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr he',hex⟩,x,hx,hu⟩,
  refine (nat.add_le_add_right (cost_le hm) I.card).trans _,
  have hs : T \ (y ∪ I) = T \ y \ I,
  { ext i, simp only [mem_sdiff,mem_union,not_or_distrib,and_assoc] },
  rw [hbest,hs,card_sdiff_add_card_eq_card ht]
end

lemma cost_count (ha : ∀ x ∈ A, x ⊆ N) (hf : ∀ y ∈ F, y ⊆ N)
  (hT : T ∈ small_part A F K) (R Q : finset α) (d : ℕ) :
  d+1 + cost A F N (R ∪ Q) T ≤
    (if T ∈ low A F N R Q d then d+1 else 0) + cost A F N R T :=
begin
  obtain ⟨z,hz,_⟩ := start_feasible hf hT R,
  obtain ⟨y,hy,hbest,_⟩ := cost_best
    (show (feasible A F N R T).nonempty, from ⟨z,hz⟩),
  obtain ⟨hch,x,hx,he⟩ := mem_filter.mp hy,
  have hn : T ⊆ N := by rw [←he]; exact union_subset (ha x hx)
    (mem_powerset.mp (mem_filter.mp hch).1),
  obtain ⟨v,hv,hv'⟩ := (mem_filter.mp hch).2,
  have hd : disjoint (x \ y) R,
  { apply disjoint_left.mpr, intros i hi hir,
    have hi' : ({i} : finset α) ⊆ x \ y := singleton_subset_iff.mpr hi,
    have hplus : expanded F (R ∪ ∅) (y ∪ {i}),
    { refine ⟨v,hv,_⟩, rw [union_empty], intros j hj,
      have ne : j ≠ i := λ e, hj (e.symm ▸ hir),
      simpa only [mem_union,mem_singleton,ne,or_false] using hv' j hj },
    have h := cost_add hn hx he hch hbest hi' hplus,
    rw [union_empty,card_singleton] at h, exact (nat.not_succ_le_self _ h) },
  split_ifs with h,
  { have hplus : expanded F (R ∪ Q) (y ∪ ∅) :=
      ⟨v,hv,by rw [union_empty]; exact λ j hj,hv' j (λ hr,hj (mem_union.mpr (or.inl hr)))⟩,
    have h₀ := cost_add hn hx he hch hbest (empty_subset _) hplus,
    rw [card_empty,add_zero] at h₀, exact nat.add_le_add_left h₀ _ },
  { rw [zero_add], by_contra hn',
    have hlt := lt_of_not_ge hn',
    apply h, rw [←he],
    refine low_of hch hx (ha x hx) hd _,
    intros I hi hplus, have h₀ := cost_add hn hx he hch hbest hi hplus,
    omega }
end

def debt (A F : finset (finset α)) (N R : finset α) (K : ℕ) :=
  ∑ T in small_part A F K, cost A F N R T

lemma debt_initial (A : finset (finset α)) (hf : ∀ y ∈ F, y ⊆ N) (K : ℕ) :
  debt A F N ∅ K ≤ (small_part A F K).card * K :=
begin
  unfold debt,
  have h : (∑ T in small_part A F K, cost A F N ∅ T) ≤ ∑ T in small_part A F K, K :=
    sum_le_sum (λ T hT, cost_initial hf hT ∅),
  simpa only [sum_const,nsmul_eq_mul,nat.cast_id] using h
end

lemma debt_count (ha : ∀ x ∈ A, x ⊆ N) (hf : ∀ y ∈ F, y ⊆ N)
  (R Q : finset α) (K d : ℕ) :
  (small_part A F K).card * (d+1) + debt A F N (R ∪ Q) K ≤
    (low A F N R Q d).card * (d+1) + debt A F N R K :=
begin
  have h : (∑ T in small_part A F K, (d+1 + cost A F N (R ∪ Q) T)) ≤
      ∑ T in small_part A F K, ((if T ∈ low A F N R Q d then d+1 else 0) + cost A F N R T) :=
    sum_le_sum (λ T hT, cost_count ha hf hT R Q d),
  simp only [sum_add_distrib] at h,
  rw [←sum_filter] at h,
  simp only [sum_const,nsmul_eq_mul,nat.cast_id,←mul_add] at h,
  refine h.trans (nat.add_le_add_right (nat.mul_le_mul_right _ (card_le_of_subset _)) _),
  exact λ T hT,(mem_filter.mp hT).2
end

end graph
end ds_audit
