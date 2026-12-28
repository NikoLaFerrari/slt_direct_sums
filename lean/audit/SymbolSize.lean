/-
The first and second minimax values distinguish the relevant finite sizes. With only finite laws, all infinite sizes give the same second value.
-/
import .SymbolValue

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace symbol
open duo

variables {K U V : Type} {S : K → U → V} {v : ℝ}

def symbol_value (H : Type) (v : ℝ) : Prop :=
   (∃ f : fintype H,v = alpha (@fintype.card H f)) ∨ (infinite H ∧ v=1/4)

def same_size (H K : Type) : Prop :=
   (∃ (f : fintype H) (g : fintype K), @fintype.card H f = @fintype.card K g) ∨
   (infinite H ∧ infinite K)

lemma below_quarter {m : ℝ} (pos : 0 < m) : alpha m < 1/4 :=
begin
  unfold alpha, rw [div_lt_iff (by linarith : 0 < 4*m)], linarith
end

lemma increasing {m n : ℝ} (pos : 0 < m) (q : 0 < n) :
   alpha m ≤ alpha n ↔ m ≤ n :=
begin
  unfold alpha, rw [div_le_div_iff (by linarith : 0 < 4*m) (by linarith : 0 < 4*n)],
  split; intro h; linarith only [h]
end

lemma at_size (g : standard T) (gv : next_risk T v) : symbol_value H v :=
begin
  cases fintype_or_infinite H with f h,
  { exact or.inl ⟨f,unique gv (two_value (g.1 f))⟩ },
  { exact or.inr ⟨h,unique gv (two_value (g.2 h))⟩ }
end

lemma unmixed [nonempty H] (f : fintype H) (finite : v=alpha (@fintype.card H f))
  (inf : v=1/4) : false :=
begin
  letI := f,
  exact (below_quarter (npos H)).ne (finite.symm.trans inf)
end

lemma size_eq [nonempty H] [nonempty K] (a : symbol_value H v)
    (b : symbol_value K v) : same_size H K :=
begin
  rcases a with ⟨f,h⟩|⟨ff,h⟩; rcases b with ⟨g,k⟩|⟨gg,k⟩,
  { letI := f, letI := g,
    have E : alpha (n H)=alpha (n K) := h.symm.trans k,
    have U := (increasing (npos H) (npos K)).mp E.le,
    have L := (increasing (npos K) (npos H)).mp E.ge,
    have e := le_antisymm U L, unfold n at e,
    exact or.inl ⟨f,g, by exact_mod_cast e⟩ },
  { exact (unmixed f h k).elim },
  { exact (unmixed g k h).elim },
  { exact or.inr ⟨ff,gg⟩ }
end

lemma size_gap [nonempty H] (a : symbol_value H v) (k : ℕ) (pos : 0 < k) :
    v ≤ alpha k ∨ alpha ((k:ℝ)+1) ≤ v :=
begin
  have p : 0 < (k:ℝ) := by exact_mod_cast pos,
  have r : 0 < (k:ℝ)+1 := by linarith,
  rcases a with ⟨f,h⟩|⟨_,h⟩,
  { letI := f, rw [h],
    rcases le_or_gt (fintype.card H) k with le|gt,
    { left, apply (increasing (npos H) p).mpr, unfold n, exact_mod_cast le },
    { right, apply (increasing r (npos H)).mpr, unfold n, exact_mod_cast gt } },
  { exact or.inr ((below_quarter r).le.trans h.ge) }
end

lemma gaps [nonempty H] (a : symbol_value H v) :
   (v ≤ 1/8 ∨ 1/6 ≤ v) ∧ (v ≤ 1/6 ∨ 3/16 ≤ v) ∧ (v ≤ 3/16 ∨ 1/5 ≤ v) :=
begin
  have p := size_gap a 2 (by norm_num),
  have q := size_gap a 3 (by norm_num),
  have r := size_gap a 4 (by norm_num),
  norm_num [alpha] at p q r,
  exact ⟨p,q,r⟩
end

lemma spread (e : same_size H K) (a : several H) : several K :=
begin
  intro g,
  rcases e with ⟨f,h,eq⟩|⟨_,inf⟩,
  { rw [subsingleton.elim g h,← eq], exact a f },
  { exact ((is_empty_fintype.mpr inf).false g).elim }
end

lemma shared_size (a : standard T) (b : standard S) (e : same_size H K) :
   ∃ w,next_risk T w ∧ next_risk S w :=
begin
  rcases e with ⟨f,g,eq⟩|⟨h,k⟩,
  { refine ⟨_,two_value (a.1 f),_⟩, rw [eq], exact two_value (b.1 g) },
  { exact ⟨_,two_value (a.2 h),two_value (b.2 k)⟩ }
end

end symbol

end agnostic
end ds_audit
