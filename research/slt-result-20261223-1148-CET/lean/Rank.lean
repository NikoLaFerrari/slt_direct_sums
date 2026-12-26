/-
List DS dimension. A wide line contains a list of more than k distinct
values on the specified input. Only finite witnesses are considered.
-/
import .RecordLists
noncomputable theory
namespace ds
namespace rank
open records extend
local attribute [instance] classical.prop_decidable
variables {A B D R Y : Type} {k l m a b n : ℕ}

def wide (k : ℕ) (p : Y → Prop) : Prop :=
  ∃ s : list Y,simple s ∧ k < s.length ∧ ∀ y ∈ s,p y

def line (t : R → D → Y) (r : R) (i : D) (y : Y) :=
  ∃ z,same_off i (t z) (t r) ∧ t z i = y

def full (k : ℕ) (t : R → D → Y) :=
  listed R ∧ nonempty R ∧ ∀ r i,wide k (line t r i)

def shatters (F : family) (k n : ℕ) :=
  ∃ (D : Type) (q : D → F.X) (R : Type) (r : R → F.H),
    size D n ∧ full k (F.trace q r)
def bound (F : family) (k n : ℕ) := ∀ m,shatters F k m → m ≤ n

lemma thin {p : A → Prop} (h : ¬wide k p) :
  width (λ _ : A,()) k p :=
begin
  intros x s hs all,by_contra no,
  exact h ⟨s,hs,lt_of_not_ge no,λ y hy,(all y hy).2⟩
end

lemma project {p : A → Prop} {q : B → Prop} {Z : A × B → Prop}
  (h : wide m Z) (ml : k*l ≤ m) (first : ¬wide k p)
  (sub : ∀ t,Z t → p t.1 ∧ q t.2) : wide l q :=
begin
  by_contra ng,
  cases h with s hs,
  have top := (thin first).prod (thin ng) ((),()) s hs.1
    (λ t ht,⟨rfl,sub t (hs.2.2 t ht)⟩),
  exact (not_le_of_gt hs.2.1) (le_trans top ml)
end

lemma full.unique {t : R → D → Y} (h : full k t) (hk : 0 < k)
  {i j} (z : ∀ r,t r i = t r j) : i = j :=
begin
  by_contra n,cases h.2.1 with r,
  cases h.2.2 r i with s hs,
  have small : s.length ≤ [t r j].length,
  { apply hs.1.le, intros x hx, cases hs.2.2 _ hx with u hu,
    left,exact hu.2.symm.trans ((z u).trans (hu.1 j (ne.symm n))) },
  exact (not_le_of_gt hs.2.1) (le_trans small hk)
end

lemma full.inputs {F : family} {q : D → F.X} {r : R → F.H}
  (c : full k (F.trace q r)) (hk : 0 < k) : function.injective q :=
begin
  intros i j e, apply c.unique hk, intro x,unfold family.trace, rw e
end

lemma split_list {s : list A} (h : simple s) (c : n ≤ s.length) :
  ∃ u v : list A,s = u ++ v ∧ u.length = n ∧ simple u ∧ simple v ∧
                           (∀ i ∈ u, i ∉ v) :=
begin
  induction n with n ih generalizing s,
  { exact ⟨[],s,rfl,rfl,trivial,h,λ i e,false.elim e⟩ },
  cases s with p s, {exact false.elim (nat.not_succ_le_zero _ c)},
  rw simple at h,
  cases ih h.2 (nat.le_of_succ_le_succ c) with u t,cases t with v t,
  have no : p ∉ u ++ v := by rw ←t.1;exact h.1,
  refine ⟨p :: u,v,congr_arg (list.cons p) t.1, congr_arg nat.succ t.2.1,
          ⟨λ e,no (list.mem_append.2 (or.inl e)),t.2.2.1⟩,t.2.2.2.1,_⟩,
  intros i e,cases e with e e,
  { subst i,exact λ z,no (list.mem_append.2 (or.inr z)) },
  { exact t.2.2.2.2 _ e }
end

end rank
end ds
