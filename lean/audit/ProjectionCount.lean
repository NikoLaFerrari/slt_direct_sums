/-
Project a second family off R. For each fixed available word y, the number
of low-gain targets is bounded by the number of admissible masks j, via
Sauer's shattering inequality on the residual patterns of the first family.
-/
import .Shattering
import data.finset.prod
import tactic.linarith

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

variables {α β : Type*} [decidable_eq α] [decidable_eq β]

/-- Disjoint union stored as pairs. -/
def assemble (s : finset α) (t : α → finset β) :=
  s.bUnion (λ i, (t i).image (prod.mk i))

lemma mem_assemble {s : finset α} {t : α → finset β} {i : α} {x : β} :
  (i,x) ∈ assemble s t ↔ i ∈ s ∧ x ∈ t i :=
by simp [assemble]

lemma card_assemble (s : finset α) (t : α → finset β) :
  (assemble s t).card = ∑ i in s, (t i).card :=
begin
  unfold assemble,
  rw [card_bUnion],
  { refine sum_congr rfl _,
    intros i hi,
    exact card_image_of_injective _ (λ x y h,congr_arg prod.snd h) },
  { intros i hi j hj hne,
    rw disjoint_left, intros u hu hv,
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu,
    obtain ⟨y,hy,he⟩ := mem_image.mp hv,
    exact hne (congr_arg prod.fst he.symm) }
end

variables {A F : finset (finset α)} {N R Q W y j : finset α} {t a b d : ℕ}

def choices (F : finset (finset α)) (N R : finset α) :=
  N.powerset.filter (expanded F R)

def few (F : finset (finset α)) (R Q y : finset α) (d : ℕ) (D : finset α) :=
  ∀ I : finset α, I ⊆ D → expanded F (R ∪ Q) (y ∪ I) → I.card ≤ d

def residual (A F : finset (finset α)) (N R Q : finset α) (d : ℕ) (y : finset α) :=
  (traces A (N \ y)).filter (λ D, disjoint D R ∧ few F R Q y d D)

/-- The set whose cardinality is N_d(R,Q) when A is a family on N. -/
def low (A F : finset (finset α)) (N R Q : finset α) (d : ℕ) :=
  (choices F N R).bUnion (λ y, (residual A F N R Q d y).image (λ D, y ∪ D))

def masks (F : finset (finset α)) (N R Q : finset α) (a d : ℕ) (y : finset α) :=
  N.powerset.filter (λ j, j.card ≤ a ∧ disjoint j R ∧ disjoint j y ∧ few F R Q y d j)

def candidates (F : finset (finset α)) (N R : finset α) (a d : ℕ) (Q : finset α) :=
  assemble (choices F N R) (masks F N R Q a d)

def triples (F : finset (finset α)) (N R : finset α) (a t d : ℕ) :=
  assemble (powerset_len t (N \ R)) (candidates F N R a d)

lemma low_of (hy : y ∈ choices F N R) {x : finset α} (hx : x ∈ A)
  (hxn : x ⊆ N) (hr : disjoint (x \ y) R) (h : few F R Q y d (x \ y)) :
  x ∪ y ∈ low A F N R Q d :=
begin
  have he : x ∩ (N \ y) = x \ y,
  { ext i, simp only [mem_inter,mem_sdiff], exact
      ⟨λ s,⟨s.1,s.2.2⟩,λ s,⟨s.1,hxn s.1,s.2⟩⟩ },
  refine mem_bUnion.mpr ⟨y,hy,mem_image.mpr
    ⟨x \ y,mem_filter.mpr ⟨mem_trace.mpr ⟨x,hx,he⟩,hr,h⟩,_⟩⟩,
  rw [union_comm,sdiff_union_self_eq_union]
end

lemma residual_bound (ha : budget A a) (F : finset (finset α))
  (N R Q : finset α) (d : ℕ) (y : finset α) :
  (residual A F N R Q d y).card ≤ (masks F N R Q a d y).card :=
begin
  have sub : residual A F N R Q d y ⊆ traces A (N \ y) := filter_subset _ _,
  have hs : ∀ D ∈ residual A F N R Q d y, D ⊆ N \ y :=
    λ D hD, traces_within A _ _ (sub hD),
  refine (sh_count hs).trans (card_le_of_subset _),
  intros j hj,
  obtain ⟨hjy,hsh⟩ := mem_sh.mp hj,
  obtain ⟨D,hD,hsub⟩ := hsh.full,
  obtain ⟨hR,hfew⟩ := (mem_filter.mp hD).2,
  refine mem_filter.mpr ⟨mem_powerset.mpr (subset.trans hjy (sdiff_subset _ _)),
    (ha.project _).sub sub j hsh,disjoint_left.mpr _,disjoint_left.mpr _,_⟩,
  { exact λ i hi, disjoint_left.mp hR (hsub hi) },
  { exact λ i hi, (mem_sdiff.mp (hjy hi)).2 },
  { exact λ I hi, hfew I (subset.trans hi hsub) }
end

lemma low_bound (ha : budget A a) (F : finset (finset α))
  (N R Q : finset α) (d : ℕ) :
  (low A F N R Q d).card ≤ (candidates F N R a d Q).card :=
begin
  unfold low candidates, rw [card_assemble],
  refine card_bUnion_le.trans (sum_le_sum _),
  exact λ y _, card_image_le.trans (residual_bound ha F N R Q d y)
end

lemma sum_low (ha : budget A a) (F : finset (finset α))
  (N R : finset α) (t d : ℕ) :
  (∑ Q in powerset_len t (N \ R), (low A F N R Q d).card) ≤
    (triples F N R a t d).card :=
begin
  unfold triples, rw [card_assemble],
  exact sum_le_sum (λ Q _, low_bound ha F N R Q d)
end

end graph
end ds_audit
