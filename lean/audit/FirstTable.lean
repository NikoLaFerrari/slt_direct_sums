/-
Actual three-label correctness rows. Label 2 is none and the two
binary labels are some ff and some tt. The order assigns distinct
ranks to comparisons in any desired order.
-/
import .FirstUnion

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace one
open uniform

variables {J I B K : Type}

open sum
abbreviation point (J I B K : Type) := (J × I) ⊕ (bool × B) ⊕ option K
abbreviation obs (J I B K : Type) := point J I B K × option bool

def query : obs J I B K → record J I
| (inl (j,i),some b) := inl (j,i,b)
| (inl _,none) := inr tt
| (inr _,none) := inr tt
| (inr _,some _) := inr ff

def cmp (r : bool × B → ℕ) : obs J I B K → bool × B → Prop
| (inl _,y) _ := y=none
| (inr (inl x),some tt) l := x=l
| (inr (inl x),some ff) l := r x < r l
| (inr (inl x),none) l := r l < r x
| (inr (inr _),y) _ := y=some ff

def mark : obs J I B K → K → Prop
| (inl _,y) _ := y=none
| (inr (inl x),y) _ := some x.1 = y
| (inr (inr u),y) k := y = some (if u=some k then tt else ff)

def sing : obs J I B K → Prop
| (inr (inl _),some tt) := true
| _ := false

def label (b : B) : obs J I B K → bool × B
| (inr (inl x),_) := x
| _ := (tt,b)

def dir : obs J I B K → bool
| (inr (inl _),none) := ff
| _ := tt

variables [fintype J] [fintype I] [fintype B] [fintype K]

lemma table_sing (r : bool × B → ℕ) (b : B) :
    singleton_rows (@sing J I B K) (label b) (cmp r) mark :=
begin
  rintro ⟨x,y⟩ h,
  rcases x with w|i|k,
  { exact false.elim h },
  { rcases y with _|(_|_),
    { exact false.elim h }, { exact false.elim h },
    exact ⟨λ j,iff.rfl,λ j,by simp [mark,label]⟩ },
  { exact false.elim h }
end

lemma order_row (r : bool × B → ℕ) {z : obs J I B K} (h : ¬sing z) (u v : bool × B)
    (e : r u ≤ r v) :
    (dir z=tt → cmp r z u → cmp r z v) ∧ (dir z=ff → cmp r z v → cmp r z u) :=
begin
  rcases z with ⟨x,y⟩,
  rcases x with w|i|k,
  { exact ⟨λ _ a,a,λ _ a,a⟩ },
  { rcases y with _|(_|_),
    { exact ⟨λ k,(bool.no_confusion k),λ _ a,lt_of_le_of_lt e a⟩ },
    { exact ⟨λ _ a,lt_of_lt_of_le a e,λ k,(bool.no_confusion k)⟩ },
    { exact (h trivial).elim } },
  { exact ⟨λ _ a,a,λ _ a,a⟩ }
end

lemma table_mono (r : bool × B → ℕ) :
    monotone_rows (@sing J I B K) dir (cmp r) :=
begin
  intros z a u b e,
  by_cases k : ∀ i,cmp r z i → cmp r u i,
  { exact or.inl k },
  obtain ⟨i,k⟩ := not_forall.mp k,
  obtain ⟨l,m⟩ := not_imp.mp k,
  right,intros j g,
  cases h : dir z,
  { rcases le_total (r j) (r i) with c|c,
    { exact (order_row r a j i c).2 h l },
    { exact (m ((order_row r b i j c).2 (e.symm.trans h) g)).elim } },
  { rcases le_total (r i) (r j) with c|c,
    { exact (order_row r a i j c).1 h l },
    { exact (m ((order_row r b j i c).1 (e.symm.trans h) g)).elim } }
end

abbreviation larger (r : bool × B → ℕ) :=
  matrix (@query J I B K) (cmp r) mark

lemma value_upper [nonempty I] [nonempty B] [nonempty K]
    (r : bool × B → ℕ) (ej : 8 ≤ fintype.card J) (ei : 4 ≤ fintype.card I)
    (size : fintype.card K+12 ≤ fintype.card B)
    {p : obs J I B K → ℝ} (hp : law p) :
    first_value p (larger r) ≤ 1 - 1/cap_total J I B :=
upper_matrix hp ej ei size query (table_sing r (classical.arbitrary B)) (table_mono r)

end one
end ds_audit
