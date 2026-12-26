/-
In each block of a+1 inputs choose one line with at most k first labels.
The restriction never loses any changes outside the block, or at the
chosen input. Iterate on disjoint blocks.
-/
import .Rank
noncomputable theory
namespace ds
namespace rank
open extend
local attribute [instance] classical.prop_decidable
variables {D R Y : Type} {k m a b n : ℕ}

def protects (t : R → D → Y) (S : R → Prop) (i : D) :=
  ∀ r z,S r → same_off i (t z) (t r) → S z
def few (t : R → D → Y) (S : R → Prop) (k : ℕ) (i : D) :=
  ¬wide k (λ x,∃ r,S r ∧ t r i = x)

lemma few.sub {t : R → D → Y} {S T : R → Prop} {i : D} (h : few t S k i) (sub : inc T S) :
  few t T k i :=
begin
  intro bad,cases bad with l hl,apply h,refine ⟨l,hl.1,hl.2.1,_⟩,
  intros x hx, cases hl.2.2 x hx with r hr,exact ⟨r,sub _ hr.1,hr.2⟩
end

variables {F : family} {q : D → F.X} {f : R → F.H}

lemma pin (d : bound F k a) (fin : listed R)
  {s : list D} (hs : simple s) (len : s.length = a.succ)
  {S : R → Prop} (ne : ∃ r,S r) :
  ∃ (i : D) (T : R → Prop),i ∈ s ∧ inc T S ∧ (∃ r,T r) ∧
     few (F.trace q f) T k i ∧
     ∀ j,j = i ∨ j ∉ s → protects (F.trace q f) S j → protects (F.trace q f) T j :=
begin
  let I := {i : D // i ∈ s},
  let X := {r : R // S r},
  let t := F.trace q f,
  let V := F.trace (λ i : I,q i.val) (λ r : X,f r.val),
  have found : ∃ (r : X) (i : I),¬wide k (line V r i),
  { by_contra ng,cases ne with r hr,
    have c : full k V,
    { refine ⟨fin.sub S,⟨⟨r,hr⟩⟩,_⟩, intros z j,by_contra no,exact ng ⟨z,j,no⟩ },
    have le := d s.length ⟨I,_,X,_,hs.elements,c⟩,
    rw len at le,exact nat.not_succ_le_self _ le },
  cases found with r h,cases h with i thin,
  let T := λ z,S z ∧ ∀ j ∈ s,j ≠ i.val → t z j = t r.val j,
  refine ⟨i.val,T,i.property,λ z hz,hz.1,⟨r.val,r.property,λ j hj n,rfl⟩,_,_⟩,
  { intro bad,cases bad with l hl,apply thin,
    refine ⟨l,hl.1,hl.2.1,_⟩,
    intros x hx,cases hl.2.2 x hx with z hz,
    refine ⟨⟨z,hz.1.1⟩,_,hz.2⟩,
    intros j n, exact hz.1.2 j.val j.property (λ e,n (subtype.eq e)) },
  { intros j rel h r' z hr off,
    refine ⟨h _ _ hr.1 off,_⟩,intros x hx n,
    have ne : x ≠ j,
    { intro eq,subst x,cases rel with ni away,
      { exact n ni }, { exact away hx } },
    exact (off x ne).trans (hr.2 x hx n) }
end

end rank
end ds

namespace ds
namespace rank
open extend
variables {D R : Type} {k a n : ℕ} {F : family} {q : D → F.X} {f : R → F.H}

lemma blocks (d : bound F k a) (fin : listed R) (ne : nonempty R)
  {s : list D} (hs : simple s) (len : a.succ*n ≤ s.length) :
  ∃ (l : list D) (S : R → Prop),simple l ∧ l.length = n ∧ part l s ∧ (∃ r,S r) ∧
   (∀ i ∈ l,few (F.trace q f) S k i ∧ protects (F.trace q f) S i) ∧
   (∀ i,i ∉ s → protects (F.trace q f) S i) :=
begin
  induction n with n ih generalizing s,
  { refine ⟨[],λ _,true,trivial,rfl,λ _ h,false.elim h,⟨classical.choice ne,trivial⟩,
      λ _ h,false.elim h,λ i h r z hr hz,trivial⟩ },
  rw [nat.mul_succ,nat.add_comm] at len,
  cases split_list hs (le_trans (nat.le_add_right _ _) len) with u t,
  cases t with v t,
  rw [t.1,list.length_append,t.2.1] at len,
  cases ih t.2.2.2.1 (nat.le_of_add_le_add_left len) with l hh,
  cases hh with S hh,cases hh with hl hh,cases hh with ll hh,cases hh with vl hh,
  cases hh with ns hh,cases hh with ok outside,
  cases @pin D R k a F q f d fin u t.2.2.1 t.2.1 S ns with i hi,
  cases hi with T hi,cases hi with iu hi,cases hi with sub hi,
  cases hi with nt hi,cases hi with small keep,
  have no := t.2.2.2.2 _ iu,
  refine ⟨i :: l,T,⟨λ e,no (vl _ e),hl⟩,congr_arg nat.succ ll,_,nt,_,_⟩,
  { rw t.1,intros j e,rw list.mem_append,cases e with e e,
    {subst j,exact or.inl iu},{exact or.inr (vl _ e)} },
  { intros j e,cases e with e e,
    { subst j,exact ⟨small,keep i (or.inl rfl) (outside _ no)⟩ },
    { have nv : j ∉ u := λ uj,t.2.2.2.2 j uj (vl j e),
      exact ⟨(ok j e).1.sub sub,keep j (or.inr nv) (ok j e).2⟩ } },
  { intros j e,rw [t.1,list.mem_append] at e,
    exact keep j (or.inr (λ hj,e (or.inl hj))) (outside j (λ hj,e (or.inr hj))) }
end

end rank
end ds
