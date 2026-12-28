/-
Choose a block by averaging. A potential counts the number of target bits
still needed from A, minimized separately over every feasible representation.
This avoids any assumption that successive choices of words are nested.
-/
import .ProjectionStep
import data.finset.lattice

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

variables {α : Type*} [decidable_eq α]
variables {A F : finset (finset α)} {N R Q T x y I : finset α}
variables {a b d K m s t : ℕ}

def allowance (n a b s t d : ℕ) :=
  (n+a).choose a * (cap n b (s+a) * growth (t+a) d)

lemma cheap_block (ha : budget A a) (hb : budget F b)
  (hr : R ⊆ N) (hs : s ≤ N.card) (ht : R.card+t ≤ s) (d : ℕ) :
  ∃ Q : finset α, Q ⊆ N \ R ∧ Q.card = t ∧
    (t+a).choose a * (low A F N R Q d).card ≤ allowance N.card a b s t d :=
begin
  have hn : t ≤ N.card-R.card := by omega,
  have ht' : t ≤ card (N \ R) := by rwa [card_sdiff hr],
  obtain ⟨Q,hq,hmin⟩ := exists_min_image _
    (λ q, (low A F N R q d).card) (powerset_len_nonempty ht'),
  obtain ⟨hq₁,hq₂⟩ := mem_powerset_len.mp hq,
  refine ⟨Q,hq₁,hq₂,_⟩,
  let M := N.card - R.card,
  let L := (low A F N R Q d).card,
  have step := projection_step ha hb hr t d,
  have hL : M.choose t * L ≤
    (M+a).choose (t+a) * (cap N.card b (R.card+(t+a)) * growth (t+a) d),
  { refine le_trans _ step,
    have hsum : (∑ q in powerset_len t (N \ R), L) ≤
      ∑ q in powerset_len t (N \ R), (low A F N R q d).card :=
      sum_le_sum (λ q h, hmin q h),
    simpa only [sum_const,card_powerset_len,card_sdiff hr,nsmul_eq_mul,nat.cast_id] using hsum },
  have iden : (M+a).choose (t+a) * (t+a).choose a = (M+a).choose a * M.choose t,
  { rw [nat.choose_mul (nat.add_le_add_right hn a) (nat.le_add_left _ _),
       add_tsub_cancel_right,add_tsub_cancel_right] },
  have hcap : cap N.card b (R.card+(t+a)) ≤ cap N.card b (s+a) :=
    cap_mono _ _ (by rw [←add_assoc]; exact nat.add_le_add_right ht _),
  have hnum := nat.choose_le_choose a (nat.add_le_add_right (nat.sub_le N.card R.card) a),
  have hpos : 0 < M.choose t := nat.choose_pos hn,
  apply le_of_mul_le_mul_left _ hpos,
  unfold allowance,
  calc
      M.choose t * ((t+a).choose a * L)
          = (M.choose t * L) * (t+a).choose a : by ring
      ... ≤ ((M+a).choose (t+a) * (cap N.card b (R.card+(t+a)) * growth (t+a) d)) *
              (t+a).choose a : nat.mul_le_mul_right _ hL
      ... = M.choose t * ((M+a).choose a *
              (cap N.card b (R.card+(t+a)) * growth (t+a) d)) :
             by rw [mul_right_comm,iden]; ring
      ... ≤ M.choose t * ((N.card+a).choose a *
              (cap N.card b (s+a) * growth (t+a) d)) :
             nat.mul_le_mul_left _ (nat.mul_le_mul hnum (nat.mul_le_mul_right _ hcap))
end

def joined (A F : finset (finset α)) :=
  A.bUnion (λ x, F.image (λ y, x ∪ y))

lemma mem_joined : T ∈ joined A F ↔ ∃ x ∈ A, ∃ y ∈ F, x ∪ y = T :=
by simp [joined]

def small_part (A F : finset (finset α)) (K : ℕ) :=
  joined (A.filter (λ x, x.card ≤ K)) F

lemma mem_small_part : T ∈ small_part A F K ↔
  ∃ x ∈ A, card x ≤ K ∧ ∃ y ∈ F, x ∪ y = T :=
begin
  rw [small_part,mem_joined],
  split,
  { rintro ⟨x,hx,h⟩,
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,h⟩ },
  { rintro ⟨x,hx,hk,h⟩, exact ⟨x,mem_filter.mpr ⟨hx,hk⟩,h⟩ }
end

def feasible (A F : finset (finset α)) (N R T : finset α) :=
  (choices F N R).filter (λ y,∃ x ∈ A, x ∪ y = T)

lemma start_feasible (hf : ∀ y ∈ F, y ⊆ N) (hT : T ∈ small_part A F K)
  (R : finset α) :
  ∃ y ∈ feasible A F N R T, card (T \ y) ≤ K :=
begin
  obtain ⟨x,hx,hk,y,hy,rfl⟩ := mem_small_part.mp hT,
  have hch : y ∈ choices F N R :=
    mem_filter.mpr ⟨mem_powerset.mpr (hf _ hy),y,hy,λ i _,iff.rfl⟩,
  refine ⟨y,mem_filter.mpr ⟨hch,x,hx,rfl⟩,_⟩,
  refine (card_le_of_subset _).trans hk,
  intros i hi, exact (mem_union.mp (mem_sdiff.mp hi).1).resolve_right (mem_sdiff.mp hi).2
end

def cost (A F : finset (finset α)) (N R T : finset α) :=
  if h : (feasible A F N R T).nonempty then
    card (T \ classical.some (exists_min_image _ (λ y,card (T \ y)) h))
  else 0

lemma cost_best (h : (feasible A F N R T).nonempty) :
  ∃ y ∈ feasible A F N R T, cost A F N R T = card (T \ y) ∧
    ∀ z ∈ feasible A F N R T, cost A F N R T ≤ card (T \ z) :=
begin
  rw [cost,dif_pos h],
  obtain ⟨p,hp⟩ := classical.some_spec (exists_min_image _ (λ y,card (T \ y)) h),
  exact ⟨_,p,rfl,hp⟩
end

lemma cost_le (hy : y ∈ feasible A F N R T) :
  cost A F N R T ≤ card (T \ y) :=
begin
  obtain ⟨z,hz,he,h⟩ := cost_best (show (feasible A F N R T).nonempty, from ⟨y,hy⟩),
  exact h y hy
end

lemma cost_initial (hf : ∀ y ∈ F, y ⊆ N) (hT : T ∈ small_part A F K) (R : finset α) :
  cost A F N R T ≤ K :=
begin
  obtain ⟨y,hy,h⟩ := start_feasible hf hT R, exact (cost_le hy).trans h
end

end graph
end ds_audit
