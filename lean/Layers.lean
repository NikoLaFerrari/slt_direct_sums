/-
Copies arranged in three layers. The extra layer coordinate avoids any
need to fix an ordering of the functions T → trit when defining the layers.
-/
import .Listing
noncomputable theory
namespace ds
open function
local attribute [instance] classical.prop_decidable

inductive trit
| a | b | c
open trit

def up : trit → trit
| a := b
| b := c
| c := a

def down : trit → trit
| a := c
| b := a
| c := b

@[simp] lemma up_down (h : trit) : up (down h) = h := by cases h; refl
@[simp] lemma down_up (h : trit) : down (up h) = h := by cases h; refl
lemma down_ne (h : trit) : down h ≠ h := by cases h; intro he; cases he
lemma down_ne_up (h : trit) : down h ≠ up h := by cases h; intro he; cases he
lemma down_twice (h : trit) : down (down h) ≠ h := by cases h; intro he; cases he

lemma listed_trit : listed trit :=
  ⟨[a,b,c], by intro x; cases x; simp⟩

def copy (T : Type) := trit × (T → trit)
variables {T : Type}

lemma listed_copy (h : listed T) : listed (copy T) :=
  listed_trit.prod (h.funspace listed_trit)

def level (A : copy T) : trit := A.1
def source (B : copy T) (t : T) : copy T :=
  (down B.1, put B.2 t (down (B.2 t)))
def target (A : copy T) (t : T) : copy T :=
  (up A.1, put A.2 t (up (A.2 t)))

@[simp] lemma source_level (B : copy T) (t : T) :
  level (source B t) = down (level B) := rfl
@[simp] lemma target_level (A : copy T) (t : T) :
  level (target A t) = up (level A) := rfl
@[simp] lemma source_at (B : copy T) (t : T) :
  (source B t).2 t = down (B.2 t) := put_self _ _ _
lemma source_off (B : copy T) {s t : T} (ne : s ≠ t) :
  (source B t).2 s = B.2 s := put_ne _ _ ne

lemma copy_ext {A B : copy T} (h : A.1 = B.1) (k : A.2 = B.2) :
  A = B := by cases A; cases B; simp at h k; simp [h,k]

@[simp] lemma source_target (A : copy T) (t : T) :
  source (target A t) t = A :=
begin
  apply copy_ext,
  { exact down_up _ },
  funext u,
  by_cases e : u = t,
  { subst u, simp [target] },
  { rw source_off _ e, exact put_ne _ _ e }
end

@[simp] lemma target_source (B : copy T) (t : T) :
  target (source B t) t = B :=
begin
  apply copy_ext,
  { exact up_down _ },
  funext u,
  by_cases e : u = t,
  { subst u, simp [target] },
  { exact (put_ne _ _ e).trans (source_off _ e) }
end

lemma source_ne (B : copy T) (t : T) : source B t ≠ B :=
  λ h, down_ne (level B) (congr_arg (@level T) h)

lemma sources_inj (B : copy T) : injective (source B) :=
begin
  intros s t h, by_contra e,
  have q := congr_arg (λ A : copy T, A.2 s) h,
  change (source B s).2 s = (source B t).2 s at q,
  rw [source_at, source_off B e] at q,
  exact down_ne _ q
end

lemma incoming_equal {C D : copy T} {s t i j : T}
  (h : source C s = source D i) (k : source C t = source D j)
  (d : s ≠ t) : C = D :=
begin
  have si : s = i,
  { by_contra e,
    have u := congr_arg (λ A : copy T, A.2 s) h,
    have v := congr_arg (λ A : copy T, A.2 s) k,
    change (source C s).2 s = (source D i).2 s at u,
    change (source C t).2 s = (source D j).2 s at v,
    rw [source_at, source_off D e] at u,
    rw source_off C d at v,
    by_cases sj : s = j,
    { subst j, rw [source_at, ←u] at v, exact down_twice _ v.symm },
    { rw [source_off D sj, ←u] at v, exact down_ne _ v.symm } },
  subst i,
  rw [← target_source C s, h, target_source]
end

end ds
