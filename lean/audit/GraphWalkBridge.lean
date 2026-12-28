/-
A sharp graph classification result from the independently checked walk
and cut proof for words.
-/
import .GraphMasks
import .GraphReindex

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

open ds.gw
variables {A B : word → Prop} {n a b : ℕ}

lemma onto_iff : onto n A B ↔ joined (family n A) (family n B) = (range n).powerset :=
begin
  split,
  { intro h,ext s,rw [mem_joined,mem_powerset],split,
    { rintro ⟨p,hp,q,hq,rfl⟩,
      exact union_subset (family_sub n A p hp) (family_sub n B q hq) },
    { intro hs, obtain ⟨x,y,hx,hy,e⟩ := h (bits s),
      refine ⟨_,in_family.mpr ⟨x,hx,rfl⟩,_,in_family.mpr ⟨y,hy,rfl⟩,_⟩,
      ext i,rw [mem_union,support_iff,support_iff],
      by_cases hi : i < n,
      { rw [and_iff_right hi,and_iff_right hi,←e i hi,bits_iff] },
      { exact iff_of_false (λ r,hi (r.elim and.left and.left)) (λ r,hi (mem_range.mp (hs r))) } } },
  { intros h c,
    have E : support n c ∈ joined (family n A) (family n B) :=
      by rw [h];exact mem_powerset.mpr (initial _ _),
    obtain ⟨p,hp,q,hq,e⟩ := mem_joined.mp E,
    obtain ⟨x,hx,rfl⟩ := in_family.mp hp,
    obtain ⟨y,hy,rfl⟩ := in_family.mp hq,
    refine ⟨x,y,hx,hy,_⟩,intros i hi,
    have H : i ∈ support n c ↔ i ∈ support n x ∪ support n y := by rw [e],
    simpa only [mem_union,support_iff,hi,true_and] using H }
end

lemma walk_cover : possible b n ↔ cube 1 b n :=
begin
  split,
  { rintro ⟨A,B,ha,hb,h⟩,
    exact ⟨_,_,family_sub n A,family_sub n B,bound_iff.mp ha,bound_iff.mp hb,onto_iff.mp h⟩ },
  { rintro ⟨C,F,hC,hF,ha,hb,h⟩,
    refine ⟨λ s,support n s ∈ C,λ s,support n s ∈ F,_,_,_⟩,
    { rwa [bound_iff,recover hC] },
    { rwa [bound_iff,recover hF] },
    { rwa [onto_iff,recover hC,recover hF] } }
end

variables {X Y H Z W D : Type} {T : H → X → Y} {U : D → Z → W}

lemma walk_upper (ha : at_most T 1) (hb : at_most U b) :
    at_most (tensor T U) (b+b+1) :=
begin
  apply segment_suffices, intros n x v h,
  rw [spans_iff,patterns_union] at h,
  apply (ds.graph_pair b).2 n,apply walk_cover.mpr,
  exact ⟨_,_,contained _ _ _ _,contained _ _ _ _,
    budget_errors ha _ _ _,budget_errors hb _ _ _,h⟩
end

lemma walk_exact (b : ℕ) :
    ∃ C L : finset (finset ℕ), exactly (binary C) 1 ∧ exactly (binary L) b ∧
      exactly (tensor (binary C) (binary L)) (b+b+1) :=
begin
  obtain ⟨C,L,ha,hb,h⟩ := realize_cover 1 b _ (walk_cover.mp (ds.graph_pair b).1),
  exact ⟨C,L,ha,hb,walk_upper ha.1 hb.1,_,_,_,h,card_range _⟩
end

end graph
end ds_audit
