/-
Two laws attaining the bounds, one for the original words alone and
one law working at once on all intermediate column families.
-/
import .FirstList
import .FirstTable

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace one
open uniform

variables {J I B K : Type}
open sum

def ord {i : I} (u : basic J i) : obs J I B K :=
  (inl (u.1,u.2.1),some tt)

def placement {i : I} : joined J i B → obs J I B K
| (inl u) := ord u
| (inr v) := (inr (inl v),some tt)

abbreviation small_name (J I B : Type) := (J → I) ⊕ (bool × B)

def add_h : small_name J I B → name J I B K
| (inl u) := inl u
| (inr v) := inr (inl v)

def prescribe {i : I} : joined J i B → small_name J I B
| (inl u) := inl (isolate u)
| (inr v) := inr v

variables [fintype J] [fintype I] [fintype B] [fintype K]

def smaller (r : bool × B → ℕ) (z : obs J I B K) (j : small_name J I B) :=
   larger r z (add_h j)

def original (z : obs J I B K) (w : J → I) := ans w (query z)

lemma pack_small (r : bool × B → ℕ) {i : I} (u v : joined J i B) :
    @smaller J I B K _ _ _ _ r (placement u) (prescribe v) ↔ u=v :=
begin
  cases u with a b;cases v with c d,
  { change isolate c a.1=a.2.1 ↔ inl a=inl c,
    rw [basic_hit], exact sum.inl.inj_iff.symm },
  { exact iff_of_false (by { change some tt=none → false,simp }) (by simp) },
  { exact iff_of_false (by { change ff=tt → false,simp }) (by simp) },
  { exact sum.inr.inj_iff.symm }
end

instance can_choose [nonempty I] : nonempty (small_name J I B) :=
  ⟨inl (λ j,classical.arbitrary I)⟩

lemma core_example [nonempty I] (ej : 8 ≤ fintype.card J) (ei : 4 ≤ fintype.card I) :
    ∃ p : obs J I B K → ℝ,law p ∧ 1-1/slots J I ≤ first_value p original :=
begin
  obtain ⟨i⟩ : nonempty I := infer_instance,
  haveI := nonempty_basic ej ei i,
  let f : basic J i → obs J I B K := ord,
  refine ⟨on_list f,list_law f,_⟩,
  rw [← basic_size J i],
  exact attain original f isolate basic_hit
end

lemma small_example [nonempty I] (ej : 8 ≤ fintype.card J) (ei : 4 ≤ fintype.card I)
    (r : bool × B → ℕ) :
    ∃ p : obs J I B K → ℝ,law p ∧ 1-1/cap_total J I B ≤ first_value p (smaller r) :=
begin
  obtain ⟨i⟩ : nonempty I := infer_instance,
  obtain ⟨u⟩ := nonempty_basic ej ei i,
  haveI : nonempty (joined J i B) := ⟨inl u⟩,
  let f : joined J i B → obs J I B K := placement,
  refine ⟨on_list f,list_law f,_⟩,
  rw [← joined_size J i B],
  exact attain (smaller r) f prescribe (pack_small r)
end

end one
end ds_audit
