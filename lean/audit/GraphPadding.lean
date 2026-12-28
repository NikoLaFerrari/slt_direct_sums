/-
Raise a binary dimension to its exact budget without changing the trace
on the old inputs. A full cover already contains the empty set on both sides.
-/
import .GraphBinary

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

variables {N : finset ℕ} {A : finset (finset ℕ)} {n a : ℕ}

lemma new_inputs (n a : ℕ) :
    ∃ B : finset ℕ,B.card = a ∧ disjoint (range n) B :=
begin
  refine ⟨(range a).image (λ i,n+i),_,_⟩,
  { have h : function.injective (λ i : ℕ,n+i) := λ i j,nat.add_left_cancel,
    rw [card_image_of_injective _ h,card_range] },
  { apply disjoint_left.mpr,
    intros i hi hj,
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hj,
    exact (not_le_of_gt (mem_range.mp hi)) (nat.le_add_right _ _) }
end

lemma padded_budget {B : finset ℕ} (hA : ∀ s ∈ A, s ⊆ N) (he : ∅ ∈ A)
    (ha : budget A a) (hc : B.card = a) (hd : disjoint N B) :
    budget (A ∪ B.powerset) a :=
begin
  intros s hs,
  obtain ⟨p,hp,hsp⟩ := hs.full,
  cases mem_union.mp hp with g g,
  { have hn := subset.trans hsp (hA _ g),
    apply ha, intros t ht,
    obtain ⟨q,hq,rfl⟩ := hs t ht,
    cases mem_union.mp hq with u u,
    { exact ⟨q,u,rfl⟩ },
    { refine ⟨∅,he,_⟩, ext i, rw [mem_inter,mem_inter],
      exact iff_of_false (λ r,not_mem_empty _ r.1)
        (λ r,disjoint_left.mp hd (hn r.2) (mem_powerset.mp u r.1)) } },
  { exact (card_le_of_subset (subset.trans hsp (mem_powerset.mp g))).trans hc.le }
end

lemma old_patterns {B : finset ℕ} (hA : ∀ s ∈ A, s ⊆ N) (he : ∅ ∈ A) (hd : disjoint N B) :
    patterns (binary (A ∪ B.powerset)) N id (λ _,ff) = A :=
begin
  ext s,rw [pattern_iff],split,
  { rintro ⟨hs,⟨p,hp⟩,h⟩,
    have E : ∀ i ∈ N,i ∈ p ↔ i ∈ s := λ i hi,
      (binary_error ⟨p,hp⟩ i).symm.trans (h i hi),
    cases mem_union.mp hp with u u,
    { have F : p = s,
      { ext i,by_cases hi : i ∈ N,
        { exact E i hi },
        { exact iff_of_false (λ g,hi (hA p u g)) (λ g,hi (hs g)) } },
      rwa [←F] },
    { have F : s = ∅,
      { apply eq_empty_of_forall_not_mem, intros i hi,
        exact disjoint_left.mp hd (hs hi) (mem_powerset.mp u ((E i (hs hi)).mpr hi)) },
      rwa [F] } },
  { intro hs, exact ⟨hA _ hs,⟨s,mem_union.mpr (or.inl hs)⟩,λ i _,binary_error _ _⟩ }
end

lemma exact_extension (hA : ∀ s ∈ A, s ⊆ range n) (he : ∅ ∈ A) (ha : budget A a) :
    ∃ B, exactly (binary B) a ∧ patterns (binary B) (range n) id (λ _,ff) = A :=
begin
  obtain ⟨B,hc,hd⟩ := new_inputs n a,
  refine ⟨A ∪ B.powerset,⟨binary_limit (padded_budget hA he ha hc hd),
    B,id,λ _,ff,realize_binary _,hc⟩,old_patterns hA he hd⟩,
  exact λ t ht,⟨t,mem_union.mpr (or.inr (mem_powerset.mpr ht)),
    (inter_eq_left_iff_subset _ _).mpr ht⟩
end

end graph
end ds_audit
