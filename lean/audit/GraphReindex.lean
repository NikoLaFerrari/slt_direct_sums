/-
A finite list can be renumbered consecutively. Thus bounds on the length
of a shattered initial segment also control arbitrary finite index sets.
-/
import .GraphReduction

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

variables {H X Y : Type} {T : H → X → Y} {a : ℕ}

lemma renumber (N : finset ℕ) :
    ∃ f : ℕ → ℕ, (∀ i ∈ range N.card,f i ∈ N) ∧
      set.inj_on f (range N.card : set ℕ) :=
begin
  let e : ↥(range N.card) ≃ ↥N := fintype.equiv_of_card_eq (by simp),
  let f : ℕ → ℕ := λ i, if hi : i ∈ range N.card then (e ⟨i,hi⟩).val else i,
  have hf : ∀ i, ∀ hi : i ∈ range N.card, f i = (e ⟨i,hi⟩).val :=
    λ i hi,dif_pos hi,
  refine ⟨f,λ i hi,by rw [hf i hi];exact (e ⟨i,hi⟩).property,_⟩,
  intros i hi j hj h, rw [hf i hi,hf j hj] at h,
  exact congr_arg subtype.val (e.injective (subtype.ext h))
end

lemma consecutive {N : finset ℕ} {x : ℕ → X} {v : ℕ → Y} (h : spans T N x v) :
    ∃ x v, spans T (range N.card) x v :=
begin
  obtain ⟨f,hf,hi⟩ := renumber N,
  refine ⟨x ∘ f,v ∘ f,_⟩,
  intros s hs,
  obtain ⟨p,hp⟩ := h (s.image f) (image_subset_iff.mpr (λ i h,hf i (hs h))),
  refine ⟨p,_⟩, intros i h,
  rw [function.comp_apply,function.comp_apply,hp _ (hf i h)],
  refine ⟨λ g,_,λ g,mem_image_of_mem f g⟩,
  obtain ⟨j,hj,e⟩ := mem_image.mp g,
  exact hi (hs hj) h e ▸ hj
end

lemma segment_suffices (h : ∀ n x v, spans T (range n) x v → n ≤ a) : at_most T a :=
begin
  intros N x v e,obtain ⟨y,w,g⟩ := consecutive e,exact h _ _ _ g
end

end graph
end ds_audit
