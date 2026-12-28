/-
Shattering bounds for finite families. An ambient finset is used so that
the same argument applies before and after each projection.
-/
import .Projection
import .Binomial

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

variables {α : Type*} [decidable_eq α]
variables {N s t : finset α} {F G : finset (finset α)} {i : α} {a : ℕ}

def traces (F : finset (finset α)) (s : finset α) :=
  F.image (λ x, x ∩ s)

def shatters (F : finset (finset α)) (s : finset α) :=
  ∀ t, t ⊆ s → ∃ x ∈ F, x ∩ s = t

def sh (F : finset (finset α)) (N : finset α) :=
  N.powerset.filter (shatters F)

def budget (F : finset (finset α)) (a : ℕ) :=
  ∀ s, shatters F s → s.card ≤ a

def growth (n a : ℕ) := ∑ i in range (a+1), n.choose i

lemma mem_trace : t ∈ traces F s ↔ ∃ x ∈ F, x ∩ s = t :=
mem_image

lemma mem_sh : s ∈ sh F N ↔ s ⊆ N ∧ shatters F s :=
by simp only [sh,mem_filter,mem_powerset]

lemma shatters.full (h : shatters F s) : ∃ x ∈ F, s ⊆ x :=
begin
  obtain ⟨x,hx,he⟩ := h s subset.rfl,
  exact ⟨x,hx,(inter_eq_right_iff_subset _ _).mp he⟩
end

lemma subfamily (hn : i ∉ N) (F : finset (finset α)) :
  sh (F.member_subfamily i ∪ F.non_member_subfamily i) N ⊆
    (sh F (insert i N)).non_member_subfamily i :=
begin
  intros s h,
  obtain ⟨hs,hu⟩ := mem_sh.mp h,
  have hi : i ∉ s := λ v, hn (hs v),
  refine mem_non_member_subfamily.mpr ⟨mem_sh.mpr
    ⟨subset.trans hs (subset_insert _ _),_⟩,hi⟩,
  intros t ht,
  obtain ⟨x,hx,hxt⟩ := hu t ht,
  rcases mem_union.mp hx with hx | hx,
  { exact ⟨insert i x,(mem_member_subfamily.mp hx).1,
      (insert_inter_of_not_mem hi).trans hxt⟩ },
  { exact ⟨x,(mem_non_member_subfamily.mp hx).1,hxt⟩ }
end

lemma two_sections (hn : i ∉ N) (F : finset (finset α)) :
  sh (F.member_subfamily i ∩ F.non_member_subfamily i) N ⊆
    (sh F (insert i N)).member_subfamily i :=
begin
  intros s h,
  obtain ⟨hs,hu⟩ := mem_sh.mp h,
  refine mem_member_subfamily.mpr ⟨mem_sh.mpr
    ⟨insert_subset_insert _ hs,_⟩,λ v, hn (hs v)⟩,
  intros t ht,
  obtain ⟨x,hx,hxt⟩ := hu _ (subset_insert_iff.mp ht),
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx,
  obtain ⟨hx',hi⟩ := mem_non_member_subfamily.mp h₂,
  by_cases hit : i ∈ t,
  { refine ⟨insert i x,(mem_member_subfamily.mp h₁).1,_⟩,
    rw [←insert_inter_distrib,hxt,insert_erase hit] },
  { exact ⟨x,hx',(inter_insert_of_not_mem hi).trans (hxt.trans (erase_eq_of_not_mem hit))⟩ }
end

lemma sh_count (hf : ∀ x ∈ F, x ⊆ N) : F.card ≤ (sh F N).card :=
begin
  induction N using finset.induction with i N hi ih generalizing F,
  { apply card_le_of_subset,
    intros s hs,
    have he := subset_empty.mp (hf s hs), subst s,
    refine mem_sh.mpr ⟨subset.rfl,λ t ht,⟨∅,hs,_⟩⟩,
    rw [subset_empty.mp ht,empty_inter] },
  have g : ∀ x ∈ F.member_subfamily i, x ⊆ N,
  { intros x hx, obtain ⟨hm,hn⟩ := mem_member_subfamily.mp hx,
    exact (subset_insert_iff_of_not_mem hn).mp (subset.trans (subset_insert i x) (hf _ hm)) },
  have g' : ∀ x ∈ F.non_member_subfamily i, x ⊆ N,
  { intros x hx, obtain ⟨hm,hn⟩ := mem_non_member_subfamily.mp hx,
    exact (subset_insert_iff_of_not_mem hn).mp (hf _ hm) },
  have m : ∀ x ∈ F.member_subfamily i ∪ F.non_member_subfamily i, x ⊆ N :=
    λ x hx, (mem_union.mp hx).elim (g x) (g' x),
  have l : ∀ x ∈ F.member_subfamily i ∩ F.non_member_subfamily i, x ⊆ N :=
    λ x hx, g x (mem_inter.mp hx).1,
  have h := add_le_add ((ih m).trans (card_le_of_subset (subfamily hi F)))
    ((ih l).trans (card_le_of_subset (two_sections hi F))),
  rw [card_union_add_card_inter,card_member_subfamily_add_card_non_member_subfamily,
      add_comm,card_member_subfamily_add_card_non_member_subfamily] at h,
  exact h
end

lemma count_small (hf : ∀ x ∈ F, x ⊆ N ∧ x.card ≤ a) : F.card ≤ growth N.card a :=
begin
  have sub : F ⊆ (range (a+1)).bUnion (λ i, powerset_len i N),
  { intros s hs,
    exact mem_bUnion.mpr ⟨s.card,mem_range.mpr (nat.lt_succ_of_le (hf s hs).2),
       mem_powerset_len.mpr ⟨(hf s hs).1,rfl⟩⟩ },
  refine (card_le_of_subset sub).trans _,
  simpa only [growth,card_powerset_len] using
    (card_bUnion_le : card ((range (a+1)).bUnion (λ i, powerset_len i N)) ≤
       ∑ i in range (a+1), (powerset_len i N).card)
end

lemma sauer (hf : ∀ x ∈ F, x ⊆ N) (ha : budget F a) :
  F.card ≤ growth N.card a :=
(sh_count hf).trans (count_small (λ x hx, ⟨(mem_sh.mp hx).1,ha x (mem_sh.mp hx).2⟩))

lemma traces_within (F : finset (finset α)) (s : finset α) :
  ∀ t ∈ traces F s, t ⊆ s :=
begin
  intros t ht,
  obtain ⟨x,hx,rfl⟩ := mem_trace.mp ht,
  exact inter_subset_right _ _
end

lemma budget.project (h : budget F a) (N : finset α) : budget (traces F N) a :=
begin
  intros s hs,
  obtain ⟨x,hx,hsub⟩ := hs.full,
  have hsn := subset.trans hsub (traces_within F N x hx),
  refine h s _,
  intros t ht,
  obtain ⟨z,hz,hzt⟩ := hs t ht,
  obtain ⟨y,hy,rfl⟩ := mem_trace.mp hz,
  rw [inter_assoc,(inter_eq_right_iff_subset _ _).mpr hsn] at hzt,
  exact ⟨y,hy,hzt⟩
end

lemma budget.sub (h : budget F a) (hs : G ⊆ F) : budget G a :=
begin
  refine λ s hg, h s _,
  intros t ht, obtain ⟨x,hx,hxt⟩ := hg t ht, exact ⟨x,hs hx,hxt⟩
end

lemma growth_mono {m n : ℕ} (hmn : m ≤ n) (a : ℕ) : growth m a ≤ growth n a :=
sum_le_sum (λ i _, nat.choose_le_choose i hmn)

end graph
end ds_audit
