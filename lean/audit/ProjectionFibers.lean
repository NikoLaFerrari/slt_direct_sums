/-
Group candidate triples (Q,y,j) by W=Q∪j and the outside pattern. All
masks in a fiber can be counted together, by projection_fiber.
-/
import .ProjectionCount
import tactic.omega

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

/-- 2^n times the projected Sauer density, including k>n. -/
def cap (n b k : ℕ) := 2 ^ min k n * growth (n-k) b

lemma growth_succ (n a : ℕ) : growth (n+1) a ≤ 2 * growth n a :=
begin
  cases a with a,
  { simp [growth] },
  { have h : growth n a ≤ growth n (a+1),
    { unfold growth, rw [sum_range_succ _ (a+1)], exact nat.le_add_right _ _ },
    have e : growth (n+1) (a+1) = growth n a + growth n (a+1),
    { unfold growth,
      rw [sum_range_succ',sum_range_succ' (λ i, n.choose i) (a+1),
          ←add_assoc, ←sum_add_distrib],
      simp only [nat.choose_zero_right],
      congr' 1 },
    rw [e,two_mul], exact add_le_add_right h _ }
end

lemma cap_mono (n b : ℕ) : monotone (cap n b) :=
begin
  apply monotone_nat_of_le_succ, intro r, unfold cap,
  by_cases h : r < n,
  { have he : n-r = n-(r+1)+1 := by omega,
    rw [min_eq_left h.le,min_eq_left (nat.succ_le_of_lt h),he,pow_succ],
    have g := nat.mul_le_mul_left (2^r) (growth_succ (n-(r+1)) b),
    simpa only [mul_assoc,mul_comm,mul_left_comm] using g },
  { have hn := le_of_not_gt h,
    have hn' : n ≤ r+1 := hn.trans (nat.le_succ _),
    rw [min_eq_right hn,min_eq_right hn',nat.sub_eq_zero_of_le hn,nat.sub_eq_zero_of_le hn'] }
end

variables {α : Type*} [decidable_eq α]
variables {A F : finset (finset α)} {N R Q W y j : finset α} {t a b d u : ℕ}

/-- The mask family simultaneously across all choices of Q and y for this outside pattern. -/
def collection (F : finset (finset α)) (R W b : finset α) (a d : ℕ) :=
  W.powerset.filter (λ j, j.card ≤ a ∧ eligible F R W b d j)

def within (F : finset (finset α)) (R W b : finset α) (a d u : ℕ) :=
  ((R.powerset.product (fiber F R W b)).product
    (assemble (collection F R W b a d) (powerset_len u))).image
    (λ p, (W \ p.2.2, b ∪ p.1.1 ∪ p.1.2, p.2.1))

def across (F : finset (finset α)) (N R : finset α) (a d u : ℕ) (W : finset α) :=
  (traces F (N \ (R ∪ W))).bUnion (λ b, within F R W b a d u)

def level (F : finset (finset α)) (N R : finset α) (a t d u : ℕ) :=
  (powerset_len (t+u) (N \ R)).bUnion (across F N R a d u)

lemma within_count (F : finset (finset α)) (R W b : finset α) (a d u : ℕ) :
  (within F R W b a d u).card ≤
    2 ^ (R.card+W.card) * growth W.card d * a.choose u :=
begin
  let J := collection F R W b a d,
  have hs : ∀ j ∈ J, card j ≤ a ∧ eligible F R W b d j :=
    λ j hj, (mem_filter.mp hj).2,
  have h₁ : (assemble J (powerset_len u)).card ≤ J.card * a.choose u,
  { rw [card_assemble],
    refine sum_le_card_nsmul _ _ _ _,
    intros j hj, rw [card_powerset_len], exact nat.choose_le_choose u (hs j hj).1 },
  have h₂ : (fiber F R W b).card * J.card ≤ 2^W.card * growth W.card d :=
    projection_fiber _ _ _ _ _ _ (λ j hj, (hs j hj).2),
  unfold within,
  refine card_image_le.trans _,
  rw [card_product,card_product,card_powerset,pow_add],
  refine (nat.mul_le_mul_left _ h₁).trans _,
  simpa only [mul_assoc] using nat.mul_le_mul_right (a.choose u)
    (nat.mul_le_mul_left (2^R.card) h₂)
end

lemma across_count (hb : budget F b) (hr : R ⊆ N) (hw : W ⊆ N \ R)
  (a d u : ℕ) :
  (across F N R a d u W).card ≤
    cap N.card b (R.card+W.card) * growth W.card d * a.choose u :=
begin
  have sub : R ∪ W ⊆ N := union_subset hr (subset.trans hw (sdiff_subset _ _)),
  have hdis : disjoint R W := disjoint_left.mpr
    (λ i hi hj, (mem_sdiff.mp (hw hj)).2 hi),
  have hc : card (R ∪ W) = R.card + W.card := card_union_eq hdis,
  have hle : R.card+W.card ≤ N.card := by rw [←hc]; exact card_le_of_subset sub,
  have hp := sauer (traces_within F (N \ (R ∪ W))) (hb.project _),
  rw [card_sdiff sub,hc] at hp,
  unfold across cap,
  refine (card_bUnion_le_card_mul (traces F (N \ (R ∪ W)))
    (λ y, within F R W y a d u) _ (λ y _, within_count F R W y a d u)).trans _,
  refine (nat.mul_le_mul_right _ hp).trans _,
  rw [min_eq_left hle],
  exact le_of_eq (by ring)
end

lemma level_count (hb : budget F b) (hr : R ⊆ N) (hu : u ≤ a) (t d : ℕ) :
  (level F N R a t d u).card ≤
    (N.card-R.card).choose (t+u) * a.choose u *
      (cap N.card b (R.card+(t+a)) * growth (t+a) d) :=
begin
  have upper : ∀ W ∈ powerset_len (t+u) (N \ R),
    (across F N R a d u W).card ≤ cap N.card b (R.card+(t+a)) * growth (t+a) d * a.choose u,
  { intros W hw, obtain ⟨hs,hc⟩ := mem_powerset_len.mp hw,
    have hl : W.card ≤ t+a := hc.le.trans (nat.add_le_add_left hu t),
    exact (across_count hb hr hs a d u).trans (nat.mul_le_mul_right _
      (nat.mul_le_mul (cap_mono _ _ (nat.add_le_add_left hl _)) (growth_mono hl _))) },
  unfold level, refine (card_bUnion_le_card_mul _ _ _ upper).trans _,
  rw [card_powerset_len,card_sdiff hr], exact le_of_eq (by ring)
end

end graph
end ds_audit
