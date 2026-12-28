/-
Finite graph-dimension projection bound. All families are subsets of the
power set of the ambient finset N. All bounds below use natural numbers,
with the positive denominators cleared in the final statement.
-/
import .ProjectionCost

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

variables {α : Type*} [decidable_eq α]
variables {A F : finset (finset α)} {N R : finset α}
variables {a b d K m s t : ℕ}

lemma telescope (ha : budget A a) (hb : budget F b)
  (hA : ∀ x ∈ A, x ⊆ N) (hF : ∀ x ∈ F, x ⊆ N)
  (hr : R ⊆ N) (hs : s ≤ N.card) (K d j : ℕ) (ht : R.card+j*t ≤ s) :
  j*(d+1)*(t+a).choose a * (small_part A F K).card ≤
    j*(d+1)*allowance N.card a b s t d + (t+a).choose a * debt A F N R K :=
begin
  induction j with j ih generalizing R,
  { simp },
  rw [nat.succ_mul] at ht,
  have ht' : R.card+t ≤ s := (nat.add_le_add_left (nat.le_add_left _ _) R.card).trans ht,
  obtain ⟨Q,hq,hc,hl⟩ := cheap_block ha hb hr hs ht' d,
  have sub : R ∪ Q ⊆ N := union_subset hr (subset.trans hq (sdiff_subset _ _)),
  have hd : disjoint R Q := disjoint_left.mpr
    (λ i hi hj, (mem_sdiff.mp (hq hj)).2 hi),
  have step : card (R ∪ Q) + j*t ≤ s := by rw [card_union_eq hd,hc,add_assoc,add_comm t]; exact ht,
  have h := ih sub step,
  have h₁ := nat.mul_le_mul_left ((t+a).choose a) (debt_count hA hF R Q K d),
  have h₂ := nat.mul_le_mul_left (d+1) hl,
  rw [nat.succ_eq_add_one],
  linarith only [h,h₁,h₂]
end

lemma small_bound (ha : budget A a) (hb : budget F b)
  (hA : ∀ x ∈ A, x ⊆ N) (hF : ∀ x ∈ F, x ⊆ N)
  (hs : m*t ≤ N.card) (hd : 2*K < m*(d+1)) :
  (t+a).choose a * (small_part A F K).card ≤ 2*allowance N.card a b (m*t) t d :=
begin
  have h := telescope ha hb hA hF (empty_subset _) hs K d m
    (show card (∅ : finset α)+m*t ≤ m*t, by simp),
  have h₁ := nat.mul_le_mul_left ((t+a).choose a) (debt_initial A hF K),
  have h₂ := nat.mul_le_mul_right ((t+a).choose a * (small_part A F K).card) hd.le,
  have hpos : 0 < m*(d+1) := (nat.zero_le _).trans_lt hd,
  apply le_of_mul_le_mul_left _ hpos,
  linarith only [h,h₁,h₂]
end

def discarded (A : finset (finset α)) (N : finset α) (K : ℕ) :=
  (A.filter (λ x : finset α,K < x.card)).bUnion (λ x,(N \ x).powerset.image (λ z,x ∪ z))

lemma discard_bound (ha : budget A a) (hA : ∀ x ∈ A, x ⊆ N) (K : ℕ) :
  2^K * (discarded A N K).card ≤ growth N.card a * 2^N.card :=
begin
  unfold discarded,
  refine (nat.mul_le_mul_left _ card_bUnion_le).trans _,
  rw [mul_sum],
  have hcount := (card_le_of_subset (filter_subset (λ x : finset α, K < x.card) A)).trans (sauer hA ha),
  refine le_trans _ (nat.mul_le_mul_right _ hcount),
  refine sum_le_card_nsmul _ _ _ _,
  intros x hx, obtain ⟨hm,hk⟩ := mem_filter.mp hx,
  refine (nat.mul_le_mul_left _ card_image_le).trans _,
  rw [card_powerset, ←pow_add,card_sdiff (hA x hm)],
  have hxn := card_le_of_subset (hA x hm),
  exact pow_le_pow (by norm_num : (1:ℕ) ≤ 2) (by omega)
end

lemma split_cover (hA : ∀ x ∈ A, x ⊆ N) (hF : ∀ x ∈ F, x ⊆ N) (K : ℕ) :
  (joined A F).card ≤ (discarded A N K).card + (small_part A F K).card :=
begin
  refine le_trans (card_le_of_subset _) (card_union_le _ _),
  intros T ht,
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_joined.mp ht,
  by_cases hk : x.card ≤ K,
  { exact mem_union.mpr (or.inr (mem_small_part.mpr ⟨x,hx,hk,y,hy,rfl⟩)) },
  { refine mem_union.mpr (or.inl (mem_bUnion.mpr
      ⟨x,mem_filter.mpr ⟨hx,lt_of_not_ge hk⟩,mem_image.mpr
        ⟨y \ x,mem_powerset.mpr _,_⟩⟩)),
    { intros i hi, obtain ⟨hil,hir⟩ := mem_sdiff.mp hi,
      exact mem_sdiff.mpr ⟨hF y hy hil,hir⟩ },
    { rw [union_comm,sdiff_union_self_eq_union,union_comm] } }
end

/-- Finite projection theorem, in integer form. Write n = N.card and
    D = choose(t+a,a). The left side is 2^K D times the number of
    covered targets. The two summands pay for discarded targets and
    the low-gain steps, respectively. -/
theorem projection_bound (ha : budget A a) (hb : budget F b)
  (hA : ∀ x ∈ A, x ⊆ N) (hF : ∀ x ∈ F, x ⊆ N)
  (hm : 0 < m) (ht : 0 < t) (hs : m*t ≤ N.card) (K : ℕ) :
  2^K * (t+a).choose a * (joined A F).card ≤
    (t+a).choose a * (growth N.card a * 2^N.card) +
    2^K * (2 * ((N.card+a).choose a *
      (cap N.card b (m*t+a) * growth (t+a) (2*K/m)))) :=
begin
  have hd : 2*K < m*(2*K/m+1) := by rw [mul_comm m]; exact (nat.div_lt_iff_lt_mul hm).mp (nat.lt_succ_self _),
  have h₁ := nat.mul_le_mul_left ((t+a).choose a) (discard_bound ha hA K),
  have h₂ := nat.mul_le_mul_left (2^K) (small_bound ha hb hA hF hs hd),
  rw [allowance] at h₂,
  have h₃ := nat.mul_le_mul_left (2^K * (t+a).choose a) (split_cover hA hF K),
  linarith only [h₁,h₂,h₃]
end

end graph
end ds_audit
