/-
Translate the core proof of the budget-one theorem. Bits beyond n are
irrelevant both for shattering and for the union operation.
-/
import .Original.GraphCut
import .GraphReduction

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

open ds.gw
variables {A B : word → Prop} {n i a : ℕ} {S : finset ℕ} {s : word}

def support (n : ℕ) (s : word) := (range n).filter (λ i,s i = tt)
def bits (S : finset ℕ) : word := λ i,to_bool (i ∈ S)
def family (n : ℕ) (A : word → Prop) :=
  (range n).powerset.filter (λ S,∃ s,A s ∧ support n s = S)

lemma support_iff : i ∈ support n s ↔ i < n ∧ s i = tt :=
by rw [support,mem_filter,mem_range]

lemma initial (n : ℕ) (s : word) : support n s ⊆ range n := filter_subset _ _

lemma bits_iff : bits S i = tt ↔ i ∈ S := to_bool_iff _

lemma unmask (hs : S ⊆ range n) : support n (bits S) = S :=
begin
  ext i,rw [support_iff,bits_iff],
  exact ⟨and.right,λ h,⟨mem_range.mp (hs h),h⟩⟩
end

lemma weight_eq (n : ℕ) (s : word) : (support n s).card = wt s n :=
begin
  unfold support,
  induction n with n h,
  { refl },
  rw [range_succ,filter_insert,wt],
  by_cases e : s n = tt,
  { rw [if_pos e,if_pos e,card_insert_of_not_mem,h],
    intro g,exact (lt_irrefl _) (mem_range.mp (mem_filter.mp g).1) },
  { rw [if_neg e,if_neg e,h] }
end

lemma in_family : S ∈ family n A ↔ ∃ s,A s ∧ support n s = S :=
begin
  rw [family,mem_filter,mem_powerset],
  refine ⟨and.right,λ g,⟨_,g⟩⟩,obtain ⟨s,h,rfl⟩ := g,exact initial _ _
end

lemma family_sub (n : ℕ) (A : word → Prop) : ∀ s ∈ family n A,s ⊆ range n :=
begin
  intros s hs,obtain ⟨p,hp,rfl⟩ := in_family.mp hs,exact initial _ _
end

lemma recover {C : finset (finset ℕ)} (hC : ∀ s ∈ C,s ⊆ range n) :
    family n (λ s,support n s ∈ C) = C :=
begin
  ext u,rw [in_family],
  refine ⟨_,λ hu,⟨bits u,by rw [unmask (hC u hu)];exact hu,unmask (hC u hu)⟩⟩,
  rintro ⟨p,hp,rfl⟩,exact hp
end

lemma mask_match : shat n A s ↔ shatters (family n A) (support n s) :=
begin
  split,
  { intros u t ht,
    obtain ⟨x,hx,e⟩ := u (bits t),
    refine ⟨_,in_family.mpr ⟨x,hx,rfl⟩,_⟩,
    ext i,rw [mem_inter],
    by_cases h : i ∈ support n s,
    { obtain ⟨k,g⟩ := support_iff.mp h,
      rw [and_iff_left h,support_iff,and_iff_right k,e i k g,bits_iff] },
    { exact iff_of_false (λ r,h r.2) (λ r,h (ht r)) } },
  { intros u c,
    obtain ⟨t,ht,eq⟩ := u (support n c ∩ support n s) (inter_subset_right _ _),
    obtain ⟨x,hx,rfl⟩ := in_family.mp ht,
    refine ⟨x,hx,_⟩,intros i hi hs,
    have E : i ∈ support n x ∩ support n s ↔ i ∈ support n c ∩ support n s := by rw [eq],
    rw [mem_inter,mem_inter,and_iff_left (support_iff.mpr ⟨hi,hs⟩),
      and_iff_left (support_iff.mpr ⟨hi,hs⟩),support_iff,support_iff,and_iff_right hi,
      and_iff_right hi] at E,
    revert E,cases x i;cases c i;simp }
end

lemma bound_iff : bound n A a ↔ budget (family n A) a :=
begin
  split,
  { intros h t g,obtain ⟨p,hp,k⟩ := g.full,
    have e := unmask (subset.trans k (family_sub n A p hp)),
    rw [←e,weight_eq],apply h,rw [mask_match,e],exact g },
  { intros h s f,rw [←weight_eq],exact h _ (mask_match.mp f) }
end

end graph
end ds_audit
