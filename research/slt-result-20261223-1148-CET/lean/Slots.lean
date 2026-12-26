/-
The class associated with a system. One tag and two slots per graph.
A color and a constant complete the input domain.
-/
import .Dimension
import .Existence
noncomputable theory
namespace ds

inductive input (I : Type)
| tag : I → input
| slot : I → bool → input
| hue : input
| blank : input

namespace input
variables {I : Type}

def dual : input I → input I
| (tag i) := tag i
| (slot i b) := slot i b
| hue := blank
| blank := hue

@[simp] lemma twice (x : input I) : dual (dual x) = x := by cases x; refl
lemma dual_inj : function.injective (@dual I) :=
λ x y h, (twice x).symm.trans ((congr_arg dual h).trans (twice y))

def pack : (I × option bool) ⊕ bool → input I
| (sum.inl (i,none)) := tag i
| (sum.inl (i,some b)) := slot i b
| (sum.inr ff) := hue
| (sum.inr tt) := blank

def unpack : input I → (I × option bool) ⊕ bool
| (tag i) := sum.inl (i,none)
| (slot i b) := sum.inl (i,some b)
| hue := sum.inr ff
| blank := sum.inr tt

lemma count {k : ℕ} (h : size I k) : size (input I) (k*3+2) :=
begin
  have inv : ∀ t : ((I × option bool) ⊕ bool), unpack (pack t) = t,
  { intro t, cases t with p b, { cases p with i o, cases o; refl }, { cases b; refl } },
  apply ((h.prod size_bool.opt).sum size_bool).of_bij pack,
  { intros a b he, rw [←inv a,he,inv b] },
  { intro a, exact ⟨unpack a,by cases a; refl⟩ }
end

end input
open input
variables {E V : Type}

lemma bool_other (b : bool) : bnot b ≠ b := by cases b; intro h; cases h
lemma bool_twice (b : bool) : bnot (bnot b) = b := by cases b; refl
lemma bool_eq_of_ne {b c : bool} (ne : b ≠ c) : bnot c = b :=
  by cases b; cases c; try { refl }; exact false.elim (ne rfl)

lemma graph.change (g : graph E V) {e : E} {x : V} (h : g.hit e x) :
  ∃ y, g.hit e y ∧ y ≠ x :=
begin
  cases h with h h, 
  { subst x, exact ⟨_,g.right e,(g.sep e).symm⟩ },
  { subst x, exact ⟨_,g.left e,g.sep e⟩ }
end

lemma graph.only_other (g : graph E V) {e : E} {x y z : V}
  (a : g.hit e x) (b : g.hit e y) (c : g.hit e z) (u : y ≠ x) (v : z ≠ x) :
  y = z :=
by cases a with a a; cases b with b b; cases c with c c; cc

namespace system
variables {I : Type} (H : system I)

structure sample :=
(w : I → H.E)
(z : H.Z)
(b : I → bool)
(x : I → H.V)
(mem : H.row w z)
(hit : ∀ i, (H.g i).hit (w i) (x i))

def labels := (bool × H.E) ⊕ (H.V ⊕ option H.Z)
def slotval (s : H.sample) (i : I) (b : bool) := if b = s.b i then s.x i else (H.g i).root
def read (s : H.sample) : input I → H.labels
| (tag i) := sum.inl (s.b i,s.w i)
| (slot i b) := sum.inr (sum.inl (H.slotval s i b))
| hue := sum.inr (sum.inr (some s.z))
| blank := sum.inr (sum.inr none)

def model : family := ⟨input I,H.labels,H.sample,H.read⟩

lemma samples : listed H.sample :=
begin
  let L := (I → H.E) × H.Z × (I → bool) × (I → H.V),
  let p := λ t : L, H.row t.1 t.2.1 ∧ ∀ i, (H.g i).hit (t.1 i) (t.2.2.2 i),
  have hL : listed L :=
    (H.fi.funspace H.fe).prod (H.fz.prod ((H.fi.funspace listed_bool).prod (H.fi.funspace H.fv))),
  let f : {t : L // p t} → H.sample := λ t,
    ⟨t.val.1,t.val.2.1,t.val.2.2.1,t.val.2.2.2,t.property.1,t.property.2⟩,
  apply (hL.sub p).surj f, intro s,
  exact ⟨⟨(s.w,s.z,s.b,s.x),s.mem,s.hit⟩,by cases s; refl⟩
end

lemma model_finite : H.model.finite :=
begin
  cases H.fi.size with k hk,
  exact ⟨(input.count hk).finite,(listed_bool.prod H.fe).sum (H.fv.sum H.fz.opt),H.samples⟩
end

lemma realize (b : I → bool) : ∃ s : H.sample, s.b = b :=
begin
  cases H.ex with w hw, cases hw with z hz,
  exact ⟨⟨w,z,b,λ i, (H.g i).lo (w i),hz,λ i, (H.g i).left _⟩,rfl⟩
end

lemma model_inhabited : H.model.inhabited :=
begin
  cases H.realize (λ _,ff) with s hs, exact ⟨⟨blank⟩,⟨s⟩⟩
end

lemma read_tag {a b : H.sample} {i : I} (h : H.read a (tag i) = H.read b (tag i)) :
  a.b i = b.b i ∧ a.w i = b.w i :=
begin
  have h' := sum.inl.inj h,
  exact ⟨congr_arg prod.fst h',congr_arg prod.snd h'⟩
end

lemma read_hue {a b : H.sample} (h : H.read a hue = H.read b hue) : a.z = b.z :=
begin
  have h' := sum.inr.inj h, have h'' := sum.inr.inj h', exact option.some.inj h''
end

lemma read_slot {a b : H.sample} {i : I} {d : bool}
  (h : H.read a (slot i d) = H.read b (slot i d)) : H.slotval a i d = H.slotval b i d :=
begin
  have h' := sum.inr.inj h, exact sum.inl.inj h'
end

lemma slot_active (a : H.sample) (i : I) {d : bool} (h : d = a.b i) :
  H.slotval a i d = a.x i := if_pos h
lemma slot_idle (a : H.sample) (i : I) {d : bool} (h : d ≠ a.b i) :
  H.slotval a i d = (H.g i).root := if_neg h

end system
end ds
