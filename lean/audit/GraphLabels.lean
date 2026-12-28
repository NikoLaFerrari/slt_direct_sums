/-
Graph shattering for total classifiers. The query points are a finite list
indexed by natural numbers. The list may repeat an input at different labels.
-/
import .ProjectionTheorem

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

variables {X Y H Z W D : Type} {S N : finset ℕ} {a b : ℕ}

def realizes (T : H → X → Y) (N : finset ℕ) (x : ℕ → X) (v : ℕ → Y)
    (s : finset ℕ) (h : H) :=
  ∀ i ∈ N, T h (x i) ≠ v i ↔ i ∈ s

def patterns (T : H → X → Y) (N : finset ℕ) (x : ℕ → X) (v : ℕ → Y) :=
  N.powerset.filter (λ s,∃ h,realizes T N x v s h)

def spans (T : H → X → Y) (N : finset ℕ) (x : ℕ → X) (v : ℕ → Y) :=
  ∀ s, s ⊆ N → ∃ h,realizes T N x v s h

def at_most (T : H → X → Y) (a : ℕ) :=
  ∀ (N : finset ℕ) x v, spans T N x v → N.card ≤ a

def exactly (T : H → X → Y) (a : ℕ) :=
  at_most T a ∧ ∃ N x v,spans T N x v ∧ N.card = a

def tensor (T : H → X → Y) (U : D → Z → W) (h : H × D) (x : X × Z) :=
  (T h.1 x.1, U h.2 x.2)

variables {T : H → X → Y} {x : ℕ → X} {v : ℕ → Y}

lemma pattern_iff : S ∈ patterns T N x v ↔ S ⊆ N ∧ ∃ h, realizes T N x v S h :=
by rw [patterns,mem_filter,mem_powerset]

lemma contained (T : H → X → Y) (N : finset ℕ) (x : ℕ → X) (v : ℕ → Y) :
    ∀ s ∈ patterns T N x v,s ⊆ N :=
λ s h,(pattern_iff.mp h).1

lemma spans_iff : spans T N x v ↔ patterns T N x v = N.powerset :=
begin
  split,
  { intro h, ext s, rw [pattern_iff,mem_powerset],
    exact ⟨and.left,λ hs,⟨hs,h _ hs⟩⟩ },
  { intros h s hs, exact (pattern_iff.mp (by rw [h];exact mem_powerset.mpr hs)).2 }
end

/-- All agreements and just one mistake force distinct input points. -/
lemma unique_inputs (h : spans T N x v) : set.inj_on x (N : set ℕ) :=
begin
  obtain ⟨g,hg⟩ := h ∅ (empty_subset _),
  intros i hi j hj eq,
  have vi : T g (x i) = v i := not_not.mp (λ u,not_mem_empty i ((hg i hi).mp u)),
  have vj : T g (x j) = v j := not_not.mp (λ u,not_mem_empty j ((hg j hj).mp u)),
  have ve : v i = v j := vi.symm.trans ((congr_arg (T g) eq).trans vj),
  obtain ⟨f,hf⟩ := h {i} (singleton_subset_iff.mpr hi),
  have d := (hf i hi).mpr (mem_singleton_self i),
  rw [eq,ve] at d,
  exact (mem_singleton.mp ((hf j hj).mp d)).symm
end

lemma budget_errors (ht : at_most T a) (N : finset ℕ) (x : ℕ → X) (v : ℕ → Y) :
    budget (patterns T N x v) a :=
begin
  intros s hs,
  obtain ⟨p,hp,hsp⟩ := hs.full,
  have hn := subset.trans hsp (contained T N x v p hp),
  apply ht s x v, intros u hu,
  obtain ⟨q,hq,rfl⟩ := hs u hu,
  obtain ⟨g,hg⟩ := (pattern_iff.mp hq).2,
  exact ⟨g,λ i hi,by rw [hg i (hn hi),mem_inter,and_iff_left hi]⟩
end

lemma error_pattern (T : H → X → Y) (N : finset ℕ) (x : ℕ → X) (v : ℕ → Y) (h : H) :
    ∃ s ∈ patterns T N x v,realizes T N x v s h :=
begin
  let s := N.filter (λ i,T h (x i) ≠ v i),
  have E : realizes T N x v s h :=
    λ i hi,by simp only [s,mem_filter,hi,true_and],
  exact ⟨s,pattern_iff.mpr ⟨filter_subset _ _,h,E⟩,E⟩
end

end graph
end ds_audit
