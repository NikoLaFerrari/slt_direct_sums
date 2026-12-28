/-
Budget for the union. The external rows may be arbitrary apart from
the two pattern conditions on comparisons and witnesses.
-/
import .FirstValue

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace one
open uniform

variables {Z J I B K : Type} [fintype Z] [fintype J] [fintype I] [fintype B] [fintype K]
variables {p : Z → ℝ} {U V : Z → Prop} {R : Z → Z → Prop} {t : ℝ}

abbreviation name (J I B K : Type) := (J → I) ⊕ ((bool × B) ⊕ K)

def matrix (d : Z → record J I) (q : Z → bool × B → Prop) (a : Z → K → Prop)
    (z : Z) : name J I B K → Prop
| (sum.inl w) := ans w (d z)
| (sum.inr (sum.inl x)) := q z x
| (sum.inr (sum.inr k)) := a z k

def mid : name J I B K → Prop
| (sum.inr (sum.inl _)) := true
| _ := false

def left : name J I B K → Prop
| (sum.inl _) := true
| _ := false

def take_word (i : I) : name J I B K → (J → I)
| (sum.inl w) := w
| _ := λ j,i

def take_mid (b : B) : name J I B K → bool × B
| (sum.inr (sum.inl x)) := x
| _ := (tt,b)

def take_end (k : K) : name J I B K → K
| (sum.inr (sum.inr h)) := h
| _ := k

def cap_total (J I B : Type) [fintype J] [fintype I] [fintype B] : ℝ :=
  slots J I + 2*fintype.card B

lemma slot_size (ej : 8 ≤ fintype.card J) (ei : 4 ≤ fintype.card I) : 4 ≤ slots J I :=
begin
  have dj : (8:ℝ) ≤ fintype.card J := by exact_mod_cast ej,
  have di : (4:ℝ) ≤ fintype.card I := by exact_mod_cast ei,
  unfold slots,linarith only [di,dj,mul_nonneg (sub_nonneg.mpr dj) (sub_nonneg.mpr di)]
end

lemma upper_core [nonempty I] (hp : law p) (ej : 8 ≤ fintype.card J) (ei : 4 ≤ fintype.card I)
    (d : Z → record J I) :
    first_value p (λ z w,ans w (d z)) ≤ 1 - 1/slots J I :=
begin
  refine use_budget hp _ (slot_size ej ei) _,
  intros s t ht g,
  exact core_bound hp.1 ht (show word_rows _ _ d s,from λ z e u,iff.rfl)
    (λ z h,h) ej ei
end

instance inhabited_name [nonempty I] : nonempty (name J I B K) :=
⟨sum.inl (λ j,classical.arbitrary I)⟩

lemma upper_matrix [nonempty I] [nonempty B] [nonempty K] (hp : law p)
    (ej : 8 ≤ fintype.card J) (ei : 4 ≤ fintype.card I)
    (size : fintype.card K+12 ≤ fintype.card B)
    (d : Z → record J I) {q : Z → bool × B → Prop} {a : Z → K → Prop}
    {S : Z → Prop} {tag : Z → bool × B} {dir : Z → bool}
    (rows : singleton_rows S tag q a) (mono : monotone_rows S dir q) :
    first_value p (matrix d q a) ≤ 1 - 1/cap_total J I B :=
begin
  have b : 4 ≤ cap_total J I B :=
    by { unfold cap_total,linarith only [slot_size ej ei,(nat.cast_nonneg (fintype.card B) : (0:ℝ) ≤ _)] },
  refine use_budget hp _ b _,intros s t ht g,
  let R := agree (matrix d q a) s,
  let W := λ z,cheap p R t z ∧ left (s z),
  let L := λ z,cheap p R t z ∧ ¬left (s z),
  let X := λ z,L z ∧ mid (s z),
  let H := λ z,L z ∧ ¬mid (s z),
  obtain ⟨i⟩ : nonempty I := infer_instance,
  obtain ⟨j⟩ : nonempty B := infer_instance,
  obtain ⟨k⟩ : nonempty K := infer_instance,
  have w : word_rows R W d (λ z,take_word i (s z)),
  { intros z e u,have h := e.2,change left (s z) at h,dsimp only [R,agree],revert h,
    rcases s z with v|x;intro h, { exact iff.rfl }, { exact (false.elim h) } },
  have n : assigned R X q (λ z,take_mid j (s z)),
  { intros z e u,have h := e.2,change mid (s z) at h,dsimp only [R,agree],revert h,
    rcases s z with v|x|y;intro h, { exact (false.elim h) }, { exact iff.rfl }, { exact (false.elim h) } },
  have m : assigned R H a (λ z,take_end k (s z)),
  { intros z e u,have h := e.2,have l := e.1.2,
    change ¬mid (s z) at h,change ¬left (s z) at l,dsimp only [R,agree],revert h l,
    rcases s z with v|x|y;intros h l, { exact (l trivial).elim }, { exact (h trivial).elim }, { exact iff.rfl } },
  have hw := core_bound hp.1 ht w (λ z e,e.1) ej ei,
  have he := extra_bound hp ht g rows mono n (λ z e,e.1.1) m (λ z e,e.1.1) size,
  rw [split _ _ (λ z,left (s z)),split _ (λ z,cheap p (agree (matrix d q a) s) t z ∧ ¬left (s z))
    (λ z,mid (s z)),cap_total,add_mul],
  exact add_le_add hw he
end

end one
end ds_audit
