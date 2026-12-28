/-
Every counted triple decodes from one of the levels. Together with the
Vandermonde count this proves the projection step before division (so no
positivity side conditions are needed).
-/
import .ProjectionFibers

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

variables {α : Type*} [decidable_eq α]
variables {A F : finset (finset α)} {N R Q W y j : finset α} {t a b d : ℕ}

lemma encode (hw : W = Q ∪ j) (hwN : W ⊆ N \ R)
  (hy : y ∈ choices F N R) (hj : j ∈ masks F N R Q a d y) :
  (Q,y,j) ∈ across F N R a d (card (W \ Q)) W :=
begin
  obtain ⟨hyN,hey⟩ := mem_filter.mp hy,
  have hs := mem_powerset.mp hyN,
  obtain ⟨_,hja,_,hjy,hfew⟩ := mem_filter.mp hj,
  let c := y ∩ (N \ (R ∪ W)),
  have ho : off (R ∪ W) c y,
  { intros i hi, dsimp only [c],
    rw [mem_inter,mem_sdiff], exact ⟨λ s,s.1,λ s,⟨s,hs s,hi⟩⟩ },
  have hc : c ∈ traces F (N \ (R ∪ W)),
  { obtain ⟨z,hz,hzy⟩ := hey,
    refine mem_trace.mpr ⟨z,hz,_⟩,
    dsimp only [c], ext i, rw [mem_inter,mem_inter],
    by_cases h : i ∈ N \ (R ∪ W),
    { have hi : i ∉ R := λ hr, (mem_sdiff.mp h).2 (mem_union.mpr (or.inl hr)),
      exact and_congr (hzy i hi).symm iff.rfl },
    { simp [h] } },
  have hjw : j ⊆ W := by rw [hw]; exact subset_union_right _ _,
  have hqw : Q ⊆ W := by rw [hw]; exact subset_union_left _ _,
  have hcol : j ∈ collection F R W c a d :=
    mem_filter.mpr ⟨mem_powerset.mpr hjw,hja,Q,y,hw,ho,hjy,hfew⟩,
  have hdrop : W \ Q ⊆ j,
  { intros i hi, obtain ⟨hm,hn⟩ := mem_sdiff.mp hi,
    rw [hw,mem_union] at hm, exact hm.resolve_left hn },
  have he : c ∪ (y ∩ R) ∪ (y ∩ W) = y,
  { ext i, simp only [c,mem_union,mem_inter,mem_sdiff],
    split,
    { rintro ((h|h)|h); exact h.1 },
    { intro h, by_cases hi : i ∈ R,
      { exact or.inl (or.inr ⟨h,hi⟩) },
      by_cases hw : i ∈ W,
      { exact or.inr ⟨h,hw⟩ },
      exact or.inl (or.inl ⟨h,hs h,λ v, v.elim hi hw⟩) } },
  have hd : disjoint R W := disjoint_left.mpr
    (λ i hi h, (mem_sdiff.mp (hwN h)).2 hi),
  refine mem_bUnion.mpr ⟨c,hc,mem_image.mpr
    ⟨((y ∩ R,y ∩ W),(j,W \ Q)),mk_mem_product
      (mk_mem_product (mem_powerset.mpr (inter_subset_right _ _)) (actual_trace hd ho hey))
      (mem_assemble.mpr ⟨hcol,mem_powerset_len.mpr ⟨hdrop,rfl⟩⟩),_⟩⟩,
  change (W \ (W \ Q), c ∪ (y ∩ R) ∪ (y ∩ W),j) = (Q,y,j),
  rw [sdiff_sdiff_self_left,(inter_eq_right_iff_subset _ _).mpr hqw,he]
end

lemma triples_cover (F : finset (finset α)) (N R : finset α) (a t d : ℕ) :
  triples F N R a t d ⊆ (range (a+1)).bUnion (level F N R a t d) :=
begin
  rintros ⟨Q,y,j⟩ h,
  obtain ⟨hq,hp⟩ := mem_assemble.mp h,
  obtain ⟨hy,hj⟩ := mem_assemble.mp hp,
  obtain ⟨hqN,hqt⟩ := mem_powerset_len.mp hq,
  obtain ⟨hjN,hja,hjr,_⟩ := mem_filter.mp hj,
  let W := Q ∪ j,
  have hW : W ⊆ N \ R := union_subset hqN
    (λ i hi, mem_sdiff.mpr ⟨mem_powerset.mp hjN hi,disjoint_left.mp hjr hi⟩),
  have hcard : card (W \ Q) ≤ a,
  { have hsub : W \ Q ⊆ j,
    { intros i hi, exact (mem_union.mp (mem_sdiff.mp hi).1).resolve_left (mem_sdiff.mp hi).2 },
    exact (card_le_of_subset hsub).trans hja },
  have hc : W.card = t + card (W \ Q),
  { rw [←hqt,add_comm,card_sdiff_add_card_eq_card (show Q ⊆ W, from subset_union_left _ _)] },
  exact mem_bUnion.mpr ⟨_,mem_range.mpr (nat.lt_succ_of_le hcard),
    mem_bUnion.mpr ⟨W,mem_powerset_len.mpr ⟨hW,hc⟩,encode rfl hW hy hj⟩⟩
end

/-- Lemma on one projection step, with the two denominators cleared.
    Multiplication by choose(n-r,t) is implicit in summing over Q. -/
theorem projection_step (ha : budget A a) (hb : budget F b)
  (hr : R ⊆ N) (t d : ℕ) :
  (∑ Q in powerset_len t (N \ R), (low A F N R Q d).card) ≤
    (N.card-R.card+a).choose (t+a) *
      (cap N.card b (R.card+(t+a)) * growth (t+a) d) :=
begin
  refine (sum_low ha F N R t d).trans ((card_le_of_subset
    (triples_cover F N R a t d)).trans (card_bUnion_le.trans _)),
  exact sum_masks _ (λ u hu,level_count hb hr hu t d)
end

end graph
end ds_audit
