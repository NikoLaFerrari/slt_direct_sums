/-
Systems and their three invariants. Each graph has the same ambient
edge and vertex types, with unused names permitted. The coordinates
actually used by a system are the edge and color projections of its rows.
-/
import .Pairs
noncomputable theory
namespace ds

structure system (I : Type) :=
(E V Z : Type)
(fi : listed I)
(fe : listed E)
(fv : listed V)
(fz : listed Z)
(g : I → graph E V)
(row : (I → E) → Z → Prop)
(ex : ∃ w z, row w z)

variables {I : Type} {α : Type}

def same_off (i : I) (u v : I → α) := ∀ j, j ≠ i → u j = v j
lemma same_off.refl (i : I) (u : I → α) : same_off i u u := λ j h, rfl
lemma same_off.symm {i : I} {u v : I → α} (e : same_off i u v) : same_off i v u :=
  λ j h, (e j h).symm
lemma same_off.trans {i : I} {u v w : I → α} (e : same_off i u v) (f : same_off i v w) :
  same_off i u w := λ j h, (e j h).trans (f j h)

lemma same_off.put (u : I → α) (i : I) (a : α) : same_off i (ds.put u i a) u :=
  λ j h, put_ne _ _ h

lemma smaller_list {i : I} {l : list I} (h : i ∈ l) :
  ∃ t : list I, t.length.succ = l.length ∧
    (∀ j, j ∈ l → j ≠ i → j ∈ t) ∧ (∀ j, j ∈ t → j ∈ l) :=
begin
  induction l with a l ih,
  { cases h },
  { cases h with he hm,
    { subst a, exact ⟨l,rfl,λ j hj ne, or.resolve_left hj ne,λ j hj, or.inr hj⟩ },
    { cases ih hm with t ht,
      refine ⟨a :: t, congr_arg nat.succ ht.1,_,_⟩,
      { intros j hj ne, cases hj with hj hj,
        { exact or.inl hj },
        { exact or.inr (ht.2.1 j hj ne) } },
      { intros j hj, cases hj with hj hj,
        { exact or.inl hj },
        { exact or.inr (ht.2.2 j hj) } } } }
end

namespace system
variables (H : system I)

def fiber (w : I → H.E) (z : H.Z) (i : I) (e : H.E) :=
  ∃ v, H.row v z ∧ same_off i v w ∧ v i = e

def pair (i j : I) (e f : H.E) := ∃ w z, H.row w z ∧ w i = e ∧ w j = f
def color (i : I) (e : H.E) (z : H.Z) := ∃ w, H.row w z ∧ w i = e

def R := ∀ w z, H.row w z → ∀ i, (H.g i).rooted (H.fiber w z i)
def P := (∀ i j, i ≠ j → peels (H.g i) (H.g j) (H.pair i j)) ∧
  (∀ i, peels (H.g i) (parallel H.Z) (H.color i))

def C (n : ℕ) := ∀ w z, H.row w z → ∀ l : list I, l.length ≤ n →
  ∃ v y, H.row v y ∧ y ≠ z ∧ ∀ i ∈ l, v i = w i

def good (n : ℕ) : Prop := H.R ∧ H.P ∧ H.C n

def all_colors : Prop := ∀ w z, H.row w z → ∃ y, H.row w y ∧ y ≠ z

lemma all_of_C {k : ℕ} (a : H.C k) (l : list I) (cover : ∀ i, i ∈ l) (size : l.length ≤ k) :
  H.all_colors :=
begin
  intros w z hw,
  cases a w z hw l size with v h, cases h with y h,
  have eq : v = w := funext (λ i, h.2.2 i (cover i)),
  subst v, exact ⟨y,h.1,h.2.1⟩
end

lemma in_fiber {w : I → H.E} {z : H.Z} (hw : H.row w z) (i : I) :
  H.fiber w z i (w i) := ⟨w,hw,same_off.refl i w,rfl⟩

lemma rooted_of_moves (m : ∀ w z, H.row w z → ∀ i,
  (∃ e, H.fiber w z i e ∧ (H.g i).hit e (H.g i).root) ∧
    ∀ x, (H.g i).hit (w i) x → x ≠ (H.g i).root →
      ∃ e, H.fiber w z i e ∧ e ≠ w i ∧ (H.g i).hit e x) : H.R :=
begin
  intros w z hw i, refine ⟨(m w z hw i).1,_⟩,
  intros e he x hx nx, cases he with v hv, cases hv with rv hv,
  cases hv with off eq, subst e,
  cases (m v z rv i).2 x hx nx with f hf, refine ⟨f,_,hf.2⟩,
  cases hf.1 with t ht, exact ⟨t,ht.1,ht.2.1.trans off,ht.2.2⟩
end

end system
end ds
