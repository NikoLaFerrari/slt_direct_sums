/-
Binary indicators realize a set family. Changing the reference at a query
only flips its bit. A shattered list has no repeated input.
-/
import .GraphLabels

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

variables {N : finset ℕ} {A : finset (finset ℕ)} {a : ℕ}

def binary (A : finset (finset ℕ)) (p : ↥A) (i : ℕ) : bool :=
  to_bool (i ∈ p.val)

lemma binary_bit (p : ↥A) (i : ℕ) : binary A p i = tt ↔ i ∈ p.val :=
to_bool_iff _

lemma binary_error (p : ↥A) (i : ℕ) : binary A p i ≠ ff ↔ i ∈ p.val :=
begin
  rw [←binary_bit],cases binary A p i; simp
end

lemma binary_ref (x : ℕ → ℕ) (v : ℕ → bool) (h : spans (binary A) N x v) :
    shatters A (N.image x) :=
begin
  intros s hs,
  let c : ℕ → bool := λ i,to_bool (x i ∈ s),
  obtain ⟨p,hp⟩ := h (N.filter (λ i,c i ≠ v i)) (filter_subset _ _),
  have E : ∀ i ∈ N,binary A p (x i) = c i,
  { intros i hi, have hh := hp i hi,
    rw [mem_filter,and_iff_right hi] at hh,
    revert hh, cases binary A p (x i); cases c i; cases v i; simp },
  refine ⟨p.val,p.property,_⟩, ext j,
  by_cases hj : j ∈ N.image x,
  { obtain ⟨i,hi,rfl⟩ := mem_image.mp hj,
    rw [mem_inter,and_iff_left (mem_image_of_mem x hi),←binary_bit,E i hi],
    exact to_bool_iff _ },
  { rw [mem_inter],exact iff_of_false (λ h,hj h.2) (λ h,hj (hs h)) }
end

lemma binary_limit (ha : budget A a) : at_most (binary A) a :=
begin
  intros N x v h,
  have g := ha _ (binary_ref x v h),
  rwa [card_image_of_inj_on (unique_inputs h)] at g
end

lemma realize_binary (hs : shatters A N) : spans (binary A) N id (λ _,ff) :=
begin
  intros s h,
  obtain ⟨p,hp,rfl⟩ := hs s h,
  refine ⟨⟨p,hp⟩,_⟩,
  intros i hi, rw [binary_error,mem_inter,and_iff_left hi], refl
end

lemma patterns_binary (hA : ∀ p ∈ A, p ⊆ N) :
    patterns (binary A) N id (λ _,ff) = A :=
begin
  ext s,rw [pattern_iff],split,
  { rintro ⟨hs,⟨p,hp⟩,h⟩,
    have E : p = s,
    { ext i,by_cases hi : i ∈ N,
      { exact (binary_error ⟨p,hp⟩ i).symm.trans (h i hi) },
      { exact iff_of_false (λ g,hi (hA p hp g)) (λ g,hi (hs g)) } },
    rwa [←E] },
  { intro hs, exact ⟨hA _ hs,⟨s,hs⟩,λ i _,binary_error _ _⟩ }
end

end graph
end ds_audit
