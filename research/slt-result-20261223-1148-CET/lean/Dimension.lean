/-
Ordinary DS dimension. A family indexes total functions, allowing
different indices to give the same function. The family and its alphabets
may be infinite. Only the participating rows of a pseudocube must be finite.
-/
import .Finite
noncomputable theory
namespace ds
open function

variables {D X Y R S : Type}

def move (a b : D → Y) (i : D) : Prop :=
  b i ≠ a i ∧ same_off i b a

def cube (t : R → D → Y) : Prop :=
  listed R ∧ nonempty R ∧ ∀ x i, ∃ y, move (t x) (t y) i

structure family :=
(X Y H : Type)
(val : H → X → Y)

namespace family
variables (F G : family)

def finite : Prop := listed F.X ∧ listed F.Y ∧ listed F.H
def inhabited : Prop := nonempty F.X ∧ nonempty F.H
def product : family :=
  ⟨F.X × G.X,F.Y × G.Y,F.H × G.H,λ r i, (F.val r.1 i.1, G.val r.2 i.2)⟩

def trace (q : D → F.X) (r : R → F.H) (x : R) (i : D) := F.val (r x) (q i)

def shatters (n : ℕ) : Prop :=
  ∃ (D : Type) (q : D → F.X) (R : Type) (r : R → F.H), size D n ∧ cube (F.trace q r)

def at_most (n : ℕ) := ∀ m, F.shatters m → m ≤ n
def dim (n : ℕ) : Prop := F.shatters n ∧ F.at_most n

lemma product_finite (h : F.finite) (k : G.finite) : (F.product G).finite :=
  ⟨h.1.prod k.1,h.2.1.prod k.2.1,h.2.2.prod k.2.2⟩

end family

lemma cube.injective {F : family} {q : D → F.X} {r : R → F.H}
  (c : cube (F.trace q r)) : injective q :=
begin
  intros i j h, by_contra ne, cases c.2.1 with x,
  cases c.2.2 x j with y hy,
  have hi := hy.2 i ne,
  unfold family.trace at hi, rw h at hi, exact hy.1 hi
end

lemma cube.restrict {t : R → D → Y} (c : cube t) (f : X → D) (h : injective f) :
  cube (λ x i, t x (f i)) :=
begin
  refine ⟨c.1,c.2.1,_⟩, intros x i,
  cases c.2.2 x (f i) with y hy,
  exact ⟨y,hy.1,λ j ne, hy.2 (f j) (λ eq,ne (h eq))⟩
end

def used (q : D → X) (x : X) := ∃ i, q i = x

lemma cube.at_input {F : family} {q : D → F.X} {r : R → F.H}
  (c : cube (F.trace q r)) {i : F.X} (h : used q i) (x : R) :
  ∃ y, F.val (r y) i ≠ F.val (r x) i ∧
      ∀ j, used q j → j ≠ i → F.val (r y) j = F.val (r x) j :=
begin
  cases h with a ha, subst i, cases c.2.2 x a with y hy,
  refine ⟨y,hy.1,_⟩, intros j hj ne, cases hj with b hb, subst j,
  exact hy.2 b (λ eq,ne (congr_arg q eq))
end

lemma paired_eq {A B : Type} {a c : A} {b d : B} (h : a = c) (k : b = d) : 
  (a,b) = (c,d) := by subst c; subst d; refl

lemma cube.bijective_labels {t : R → D → Y} (c : cube t) {s : R → D → X}
  (h : ∀ a b i, t a i = t b i ↔ s a i = s b i) : cube s :=
begin
  refine ⟨c.1,c.2.1,_⟩, intros x i,
  cases c.2.2 x i with y hy,
  exact ⟨y,λ eq,hy.1 ((h y x i).2 eq),λ j ne,(h y x j).1 (hy.2 j ne)⟩
end

lemma size.of_bij {A B : Type} {n : ℕ} (h : size A n) (f : A → B)
  (i : injective f) (s : surjective f) : size B n :=
begin
  cases h with l h, refine ⟨l.map f,h.1.map i,_,by rw [list.length_map,h.2.2]⟩,
  intro b, cases s b with a ha, rw ←ha, exact memmap _ (h.2.1 a)
end

end ds
