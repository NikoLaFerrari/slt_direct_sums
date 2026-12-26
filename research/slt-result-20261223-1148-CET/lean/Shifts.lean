/-
An elementary two-letter shift. The shift of a projection may change
fewer words than the projection of a shift, but the former covers the
latter. No coordinate projection increases in size.
-/
import .Subtasks
noncomputable theory
namespace ds
namespace profile
open marks
local attribute [instance] classical.prop_decidable
variables {I : Type} {L t : list (I → ℕ)} {i j : I} {P Q : I → Prop}
          {b : (I → Prop) → ℕ} {u v : I → ℕ} {n a c : ℕ}

def supported (P : I → Prop) (L : list (I → ℕ)) :=
  ∀ v : I → ℕ,v ∈ L → ∀ i,¬P i → v i = 0

def downset (L : list (I → ℕ)) :=
  ∀ u v : I → ℕ,u ∈ L → (∀ i,v i ≤ u i) → v ∈ L

lemma commute (P Q : I → Prop) (v : I → ℕ) :
  mask P (mask Q v) = mask Q (mask P v) :=
begin
  funext i,by_cases hp : P i,
  { rw mask_at hp,by_cases hq : Q i,
    { rw [mask_at hq,mask_at hq,mask_at hp] },
    { rw [mask_else hq,mask_else hq] } },
  { rw mask_else hp,by_cases hq : Q i,
    { rw [mask_at hq,mask_else hp] },
    { rw mask_else hq } }
end

lemma mask_words (h : witness b n L) (hp : padded P L) :
  witness b n (L.map (mask P)) ∧ supported P (L.map (mask P)) :=
begin
  refine ⟨⟨h.1.map_on _,(list.length_map _ _).trans h.2.1,_,_⟩,_⟩,
  { intros u hu v hv e,funext i,by_cases hi : P i,
    { exact (mask_at hi _).symm.trans ((congr_fun e i).trans (mask_at hi _)) },
    { exact hp u v hu hv i hi } },
  { intros u hu i,cases from_map hu with v hv,rw ←hv.2,by_cases hi : P i,
    { rw mask_at hi,exact h.2.2.1 v hv.1 i },
    { rw mask_else hi,exact lt_of_le_of_lt (nat.zero_le _) (h.2.2.1 v hv.1 i) } },
  { intro Q,cases h.2.2.2 Q with t ht,
    refine ⟨t.map (mask P),by rw list.length_map;exact ht.1,_⟩,
    intros u hu,cases from_map hu with v hv,rw [←hv.2,commute],
    exact memmap _ (ht.2 v hv.1) },
  { intros u hu i hi,cases from_map hu with v hv,rw ←hv.2,exact mask_else hi _ }
end

def moves (L : list (I → ℕ)) (i : I) (a c : ℕ) (u : I → ℕ) :=
  u i = a ∧ put u i c ∉ L

def shift (L : list (I → ℕ)) (i : I) (a c : ℕ) (u : I → ℕ) :=
  if moves L i a c u then put u i c else u

lemma changed (h : moves L i a c u) : shift L i a c u = put u i c := if_pos h
lemma stayed (h : ¬moves L i a c u) : shift L i a c u = u := if_neg h

lemma shift_le (lt : c < a) (L : list (I → ℕ)) (u : I → ℕ) (i j : I) :
  shift L i a c u j ≤ u j :=
begin
  by_cases m : moves L i a c u,
  { rw changed m,by_cases ij : j = i,
    { subst j,rw [put_self,m.1],exact le_of_lt lt },
    { rw put_ne _ _ ij } },
  { rw stayed m }
end

lemma shift_inj (hu : u ∈ L) (hv : v ∈ L) (e : shift L i a c u = shift L i a c v) :
  u = v :=
begin
  by_cases m : moves L i a c u,
  { rw changed m at e, by_cases k : moves L i a c v,
    { rw changed k at e,funext j,by_cases h : j = i,
      { subst j,exact m.1.trans k.1.symm },
      { exact (put_ne u c h).symm.trans ((congr_fun e j).trans (put_ne v c h)) } },
    { rw stayed k at e, exact false.elim (m.2 (e.symm ▸ hv)) } },
  { rw stayed m at e,by_cases k : moves L i a c v,
    { rw changed k at e,exact false.elim (k.2 (e ▸ hu)) },
    { rw stayed k at e,exact e } }
end

lemma mask_put (hi : P i) (v : I → ℕ) (c : ℕ) :
  mask P (put v i c) = put (mask P v) i c :=
begin
  funext j,by_cases e : j = i,
  { subst j,rw [mask_at hi,put_self,put_self] },
  { rw put_ne _ _ e,by_cases hj : P j,
    { rw [mask_at hj,mask_at hj,put_ne _ _ e] },
    { rw [mask_else hj,mask_else hj] } }
end

lemma ignore_put (hi : ¬P i) (v : I → ℕ) (c : ℕ) :
  mask P (put v i c) = mask P v :=
begin
  funext j,by_cases hj : P j,
  { rw [mask_at hj,mask_at hj,put_ne _ _ (show j ≠ i,from λ e,hi (e ▸ hj))] },
  { rw [mask_else hj,mask_else hj] }
end

lemma projected_shift (hi : P i) (lt : c < a)
  (h : ∀ u ∈ L,mask P u ∈ t) (hu : u ∈ L) :
  mask P (shift L i a c u) ∈ t.map (shift t i a c) :=
begin
  have old := h u hu,
  by_cases m : moves L i a c u,
  { rw [changed m,mask_put hi],
    by_cases present : put (mask P u) i c ∈ t,
    { have stay : ¬moves t i a c (put (mask P u) i c) :=
        λ bad,ne_of_lt lt ((put_self _ _ _).symm.trans bad.1),
      rw ←stayed stay,exact memmap _ present },
    { have go : moves t i a c (mask P u) := ⟨(mask_at hi _).trans m.1,present⟩,
      rw ←changed go,exact memmap _ old } },
  { have stay : ¬moves t i a c (mask P u),
    { intro bad, apply m,refine ⟨(mask_at hi _).symm.trans bad.1,_⟩,
      intro yes,apply bad.2,rw ←mask_put hi,exact h _ yes },
    rw [stayed m,←stayed stay],exact memmap _ old }
end

lemma within.drop (h : within L P n) (i : I) (lt : c < a) :
  within (L.map (shift L i a c)) P n :=
begin
  cases h with t ht,by_cases hi : P i,
  { refine ⟨t.map (shift t i a c),by rw list.length_map;exact ht.1,_⟩,
    intros v hv,cases from_map hv with u hu,rw ←hu.2,exact projected_shift hi lt ht.2 hu.1 },
  { refine ⟨t,ht.1,_⟩,intros v hv,cases from_map hv with u hu,rw ←hu.2,
    by_cases m : moves L i a c u,
    { rw [changed m,ignore_put hi],exact ht.2 u hu.1 },
    { rw stayed m,exact ht.2 u hu.1 } }
end

lemma shift_witness (h : witness b n L) (s : supported P L) (i : I) (lt : c < a) :
  witness b n (L.map (shift L i a c)) ∧ supported P (L.map (shift L i a c)) :=
begin
  refine ⟨⟨h.1.map_on (λ u hu v hv,shift_inj hu hv),(list.length_map _ _).trans h.2.1,_,
              λ Q,(h.2.2.2 Q).drop i lt⟩,_⟩,
  { intros v hv j,cases from_map hv with u hu,rw ←hu.2,
    exact lt_of_le_of_lt (shift_le lt _ _ _ _) (h.2.2.1 u hu.1 j) },
  { intros v hv j hj,cases from_map hv with u hu,rw ←hu.2,
    exact nat.eq_zero_of_le_zero (le_trans (shift_le lt _ _ _ _) (le_of_eq (s u hu.1 j hj))) }
end

end profile
end ds
