/-
A fiber inequality for graph-dimension projections, including overlapping masks.
See graph_projections.tex, sections 5–7. The family of masks need not be
uniform in size. The proof uses positive correlation for two lower sets.
-/
import combinatorics.set_family.harris_kleitman
import data.finset.powerset
import algebra.big_operators.basic

open finset
open_locale big_operators classical
namespace ds_audit
namespace graph

variables {α : Type*} [decidable_eq α]
variables {C J : finset (finset α)} {W : finset α}

def down (F : finset (finset α)) := F.bUnion powerset

lemma mem_down {s : finset α} : s ∈ down C ↔ ∃ z ∈ C, s ⊆ z :=
by simp only [down,mem_bUnion,mem_powerset]

lemma included (F : finset (finset α)) : F ⊆ down F :=
λ s hs, mem_down.mpr ⟨s,hs,subset.rfl⟩

lemma lower (F : finset (finset α)) : is_lower_set (down F : set (finset α)) :=
begin
  intros s t h hs,
  obtain ⟨z,hz,hsub⟩ := mem_down.mp hs,
  exact mem_down.mpr ⟨z,hz,subset.trans h hsub⟩
end

lemma stays (hc : ∀ z ∈ C, z ⊆ W) : ∀ s ∈ down C, s ⊆ W :=
begin
  intros s hs,
  obtain ⟨z,hz,hsub⟩ := mem_down.mp hs,
  exact subset.trans hsub (hc z hz)
end

/-- All cross intersections have size at most d. -/
theorem fiber_bound {d : ℕ}
  (hc : ∀ z ∈ C, z ⊆ W) (hj : ∀ j ∈ J, j ⊆ W)
  (h : ∀ z ∈ C, ∀ j ∈ J, card (z ∩ j) ≤ d) :
  C.card * J.card ≤ 2 ^ W.card * ∑ i in range (d+1), W.card.choose i :=
begin
  have hsmall : down C ∩ down J ⊆ (range (d+1)).bUnion (λ i, powerset_len i W),
  { intros u hu,
    obtain ⟨hu₁,hu₂⟩ := mem_inter.mp hu,
    obtain ⟨z,hz,huz⟩ := mem_down.mp hu₁,
    obtain ⟨j,hj,huj⟩ := mem_down.mp hu₂,
    have sub : u ⊆ z ∩ j := subset_inter huz huj,
    exact mem_bUnion.mpr ⟨u.card,mem_range.mpr
      (nat.lt_succ_of_le ((card_le_of_subset sub).trans (h z hz j hj))),
      mem_powerset_len.mpr ⟨stays hc u hu₁,rfl⟩⟩ },
  refine (nat.mul_le_mul (card_le_of_subset (included C)) (card_le_of_subset (included J))).trans _,
  refine ((lower C).le_card_inter_finset' (lower J) (stays hc) (stays hj)).trans _,
  refine nat.mul_le_mul_left _ ((card_le_of_subset hsmall).trans _),
  simpa only [card_powerset_len] using
    (card_bUnion_le : card ((range (d+1)).bUnion (λ i, powerset_len i W)) ≤
       ∑ i in range (d+1), (powerset_len i W).card)
end

/-- Agreement outside a set of erased coordinates. -/
def off (R x y : finset α) := ∀ i, i ∉ R → (i ∈ x ↔ i ∈ y)

def expanded (F : finset (finset α)) (R y : finset α) :=
  ∃ x ∈ F, off R y x

/-- All traces with a single fixed outside pattern. -/
noncomputable def fiber (F : finset (finset α)) (R W b : finset α) : finset (finset α) :=
  W.powerset.filter
    (λ z, ∃ x ∈ F, off (R ∪ W) b x ∧ z = x ∩ W)

variables {F : finset (finset α)} {R b y Q j : finset α} {d : ℕ}

lemma mem_fiber {z : finset α} :
  z ∈ fiber F R W b ↔ ∃ x ∈ F, off (R ∪ W) b x ∧ z = x ∩ W :=
begin
  refine ⟨λ hz, (mem_filter.mp hz).2, λ hz, mem_filter.mpr ⟨_,hz⟩⟩,
  obtain ⟨x,hx,hb,rfl⟩ := hz,
  exact mem_powerset.mpr (inter_subset_right _ _)
end

lemma actual_trace (hw : disjoint R W) (ho : off (R ∪ W) b y) (hy : expanded F R y) :
  y ∩ W ∈ fiber F R W b :=
begin
  obtain ⟨x,hx,h⟩ := hy,
  refine mem_fiber.mpr ⟨x,hx,λ i hi, (ho i hi).trans (h i _),_⟩,
  { exact λ hr, hi (mem_union.mpr (or.inl hr)) },
  { ext i, rw [mem_inter,mem_inter],
    by_cases hi : i ∈ W,
    { exact and_congr (h i (λ hR,disjoint_left.mp hw hR hi)) iff.rfl },
    { simp [hi] } }
end

/-- A mask J may have its own Q and Y. In particular we need neither
    disjointness of Q and J, nor a uniform size of the masks. -/
def eligible (F : finset (finset α)) (R W b : finset α) (d : ℕ) (j : finset α) :=
  ∃ Q y : finset α, W = Q ∪ j ∧ off (R ∪ W) b y ∧ disjoint j y ∧
   ∀ I : finset α, I ⊆ j → expanded F (R ∪ Q) (y ∪ I) → I.card ≤ d

lemma bounded_intersection (hj : eligible F R W b d j) {z : finset α}
  (hz : z ∈ fiber F R W b) :
  card (z ∩ j) ≤ d :=
begin
  obtain ⟨x,hx,hb,rfl⟩ := mem_fiber.mp hz,
  obtain ⟨Q,y,hw,hy,hdis,hsmall⟩ := hj,
  refine hsmall _ (inter_subset_right _ _) ⟨x,hx,_⟩,
  intros i hi,
  have hR : i ∉ R := λ hr, hi (mem_union.mpr (or.inl hr)),
  have hQ : i ∉ Q := λ hq, hi (mem_union.mpr (or.inr hq)),
  by_cases h : i ∈ j,
  { have hw' : i ∈ W := hw.symm ▸ (mem_union.mpr (or.inr h) : i ∈ Q ∪ j),
    have hn : i ∉ y := disjoint_left.mp hdis h,
    simp [hn,h,hw'] },
  { have hn : i ∉ R ∪ W := by simp [hw,hR,hQ,h],
    simpa [h] using (hy i hn).symm.trans (hb i hn) }
end

/-- The uniform fiber estimate, simultaneously over all admissible J. -/
theorem projection_fiber (F : finset (finset α)) (R W b : finset α) (d : ℕ)
  (J : finset (finset α)) (hj : ∀ j ∈ J, eligible F R W b d j) :
  (fiber F R W b).card * J.card ≤ 2 ^ W.card * ∑ i in range (d+1), W.card.choose i :=
begin
  refine fiber_bound _ _ (λ z hz j hj', bounded_intersection (hj j hj') hz),
  { intros z hz,
    obtain ⟨x,hx,hb,rfl⟩ := mem_fiber.mp hz,
    exact inter_subset_right _ _ },
  { intros j hm,
    obtain ⟨Q,y,hw,_⟩ := hj j hm,
    rw [hw], exact subset_union_right _ _ }
end

end graph
end ds_audit
