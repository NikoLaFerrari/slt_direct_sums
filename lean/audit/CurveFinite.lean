/-
On any one finite law, retain the observed names, a default, the comparator
and three distinct concepts. The learner will not depend on this set.
-/
import .CurveLower

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve

open sparse
variables {H K I J : Type} [fintype I] [fintype J] {L : ℝ} {n : ℕ} [nonempty (fin n)]

lemma finite_to_infinite (I H : Type) [fintype I] [infinite H] :
   nonempty (I ↪ H) :=
begin
  let e : fin (fintype.card I) ↪ ℕ := ⟨fin.val,fin.val_injective⟩,
  exact ⟨((fintype.equiv_fin I).to_embedding.trans e).trans (infinite.nat_embedding H)⟩
end

lemma three_names (many : symbol.several H) : nonempty (fin 3 ↪ H) :=
begin
  cases fintype_or_infinite H with f i,
  { letI := f, exact function.embedding.nonempty_of_card_le (by rw [fintype.card_fin]; exact many f) },
  { letI := i, exact finite_to_infinite _ _ }
end

lemma same_finite (equal : symbol.same_size H K) (e : J ↪ H) : nonempty (J ↪ K) :=
begin
  rcases equal with ⟨f,g,h⟩|⟨_,i⟩,
  { letI := f, letI := g, exact ⟨e.trans (fintype.equiv_of_card_eq h).to_embedding⟩ },
  { letI := i, exact finite_to_infinite _ _ }
end

lemma same_alphabets (equal : symbol.same_size H K) :
   alphabet_bound H n L ↔ alphabet_bound K n L :=
begin
  have inv : symbol.same_size K H,
  { rcases equal with ⟨f,g,h⟩|⟨i,j⟩,
    { exact or.inl ⟨g,f,h.symm⟩ }, { exact or.inr ⟨j,i⟩ } },
  split,
  { intros h A f p e, letI := f,
    exact h A f p (classical.choice (same_finite inv e)) },
  { intros h A f p e, letI := f,
    exact h A f p (classical.choice (same_finite equal e)) }
end

lemma finite_cover (many : symbol.several H) (a b : H) (r : I → option H) :
   ∃ (A : Type) (f : fintype A), 3 ≤ @fintype.card A f ∧
     ∃ (e : A ↪ H) (i j : A) (z : I → option A),
          a=e i ∧ b=e j ∧ ∀ x,r x=option.map e (z x) :=
begin
  obtain ⟨t⟩ := three_names many,
  let u := λ x : I,(r x).elim b id,
  let s := univ.image t ∪ insert a (insert b (univ.image u)),
  have A : a∈s := mem_union_right _ (mem_insert_self _ _),
  have B : b∈s := mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _)),
  have R : ∀ x,u x ∈ s := λ x,mem_union_right _
    (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem u (mem_univ x)))),
  let e : ↥s ↪ H := ⟨subtype.val,subtype.val_injective⟩,
  have E : ∀ x,∃ v : option ↥s,r x = option.map e v,
  { intro x, cases er : r x with h,
    { exact ⟨none,rfl⟩ },
    { have g := R x, dsimp only [u] at g, rw [er] at g,
      exact ⟨some ⟨h,g⟩,rfl⟩ } },
  have N : 3 ≤ fintype.card ↥s,
  { rw [fintype.card_coe],
    have G := card_mono (subset_union_left (univ.image t) (insert a (insert b (univ.image u)))),
    rw [card_image_of_injective _ t.injective,card_univ,fintype.card_fin] at G, exact G },
  exact ⟨↥s,by apply_instance,N,e,⟨a,A⟩,⟨b,B⟩,λ x,classical.some (E x),rfl,rfl,
     λ x,classical.some_spec (E x)⟩
end

end curve

end agnostic
end ds_audit
