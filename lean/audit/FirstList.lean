/-
Use one omitted alternative per slot and add all comparison positions.
-/
import .FirstWitness
import .FirstUnion

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace one
open uniform

variables {J I B : Type}

abbreviation basic (J : Type) (i : I) := J × {v : I // ¬v=i}
abbreviation joined (J : Type) (i : I) (B : Type) := basic J i ⊕ (bool × B)

def isolate {i : I} (u : basic J i) (j : J) : I :=
  if j=u.1 then u.2.1 else i

lemma basic_hit {i : I} (u v : basic J i) :
    isolate v u.1 = u.2.1 ↔ u=v :=
begin
  unfold isolate,split_ifs with h,
  { refine ⟨λ k,prod.ext h (subtype.ext k.symm),_⟩,
    intro e,rw [e] },
  { exact iff_of_false (ne.symm u.2.2) (λ e,h (congr_arg prod.fst e)) }
end

variables [fintype J] [fintype I] [fintype B]

lemma basic_size (J : Type) [fintype J] (i : I) :
    (fintype.card (basic J i):ℝ)=slots J I :=
begin
  have n : fintype.card {v : I // ¬v=i}=fintype.card I-1,
  { have x := fintype.card_subtype_compl (λ v : I,v=i),
    dsimp only at x, rw [fintype.card_subtype_eq] at x,exact x },
  change (fintype.card (J × {v : I // ¬v=i}):ℝ)=_,unfold slots,
  rw [fintype.card_prod,n,nat.cast_mul,nat.cast_sub (fintype.card_pos_iff.mpr ⟨i⟩),nat.cast_one]
end

lemma joined_size (J : Type) [fintype J] (i : I) (B : Type) [fintype B] :
    (fintype.card (joined J i B):ℝ)=cap_total J I B :=
begin
  change (fintype.card (basic J i ⊕ (bool × B)):ℝ)=_,unfold cap_total,
  rw [fintype.card_sum,nat.cast_add,basic_size,fintype.card_prod,fintype.card_bool,nat.cast_mul],
  norm_num
end

lemma nonempty_basic (ej : 8 ≤ fintype.card J) (ei : 4 ≤ fintype.card I)
    (i : I) : nonempty (basic J i) :=
begin
  have s : 0 < (fintype.card (basic J i):ℝ) :=
    by { rw [basic_size],linarith only [slot_size ej ei] },
  exact fintype.card_pos_iff.mp (nat.cast_pos.mp s)
end

end one
end ds_audit
