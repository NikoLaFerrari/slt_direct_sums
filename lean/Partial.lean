/-
On a partial family the value field is used only when the support
predicate holds. Every participating row must be defined on every
chosen input. Passing to these rectangles reduces bounds to total classes.
-/
import .PowerPrefix
noncomputable theory
namespace ds

structure partial_family extends family :=
(ok : H → X → Prop)

namespace partial_family

def shatters (F : partial_family) (n : ℕ) :=
  ∃ (D : Type) (q : D → F.X) (R : Type) (r : R → F.H),
    size D n ∧ cube (F.to_family.trace q r) ∧ ∀ x i, F.ok (r x) (q i)

def at_most (F : partial_family) (n : ℕ) := ∀ m,F.shatters m → m ≤ n
def dim (F : partial_family) (n : ℕ) := F.shatters n ∧ F.at_most n

def totalize (F : family) : partial_family := ⟨F,λ _ _,true⟩

lemma all_shatters (F : family) (m : ℕ) : (totalize F).shatters m ↔ F.shatters m :=
begin
  split,
  { intro w, cases w with D w, cases w with q w, cases w with R w, cases w with r w,
    exact ⟨D,q,R,r,w.1,w.2.1⟩ },
  { intro w, cases w with D w, cases w with q w, cases w with R w, cases w with r w,
    exact ⟨D,q,R,r,w.1,w.2,λ _ _,trivial⟩ }
end

lemma all_dim {F : family} {m : ℕ} (h : F.dim m) : (totalize F).dim m :=
  ⟨(all_shatters _ _).2 h.1,λ n c,h.2 n ((all_shatters _ _).1 c)⟩

structure portion (F : partial_family) :=
(D : Type)
(R : Type)
(q : D → F.X)
(r : R → F.H)
(defined_on : ∀ x i, F.ok (r x) (q i))

variables {F : partial_family} {m : ℕ}

def portion.class_of (p : portion F) : family :=
  ⟨p.D,F.Y,p.R,F.to_family.trace p.q p.r⟩

lemma portion.lift (p : portion F) (w : p.class_of.shatters m) : F.shatters m :=
begin
  cases w with D w, cases w with q w, cases w with R w, cases w with r w,
  exact ⟨D,λ i,p.q (q i),R,λ x,p.r (r x),w.1,w.2,λ x i,p.defined_on (r x) (q i)⟩
end

lemma portion.bound (p : portion F) (d : F.at_most m) : p.class_of.at_most m :=
  λ n h,d n (p.lift h)

lemma find_portion (d : F.shatters m) : ∃ p : portion F,p.class_of.shatters m :=
begin
  cases d with D d, cases d with q d, cases d with R d, cases d with r d,
  exact ⟨⟨D,R,q,r,d.2.2⟩,D,id,R,id,d.1,d.2.1⟩
end

end partial_family
end ds

namespace ds
noncomputable theory
namespace partial_family
variables {J : Type} {A : J → partial_family} {s : J} {l : list J} {k : J → ℕ} {m : ℕ}

def product_of (A : J → partial_family) : partial_family :=
  ⟨tensor (λ j,(A j).to_family), λ f x,∀ j,(A j).ok (f j) (x j)⟩

lemma product_witness :
  (product_of A).shatters m ↔
  ∃ p : Π j,portion (A j),(tensor (λ j,(p j).class_of)).shatters m :=
begin
  split,
  { intro w, cases w with D w, cases w with q w, cases w with R w, cases w with r w,
    let p : Π j,portion (A j) :=
      λ j,⟨D,R,λ i,q i j,λ x,r x j,λ x i,w.2.2 x i j⟩,
    exact ⟨p,D,λ i _j,i,R,λ x _j,x,w.1,w.2.1⟩ },
  { intro w, cases w with p w, cases w with D w, cases w with q w,
    cases w with R w, cases w with r w,
    exact ⟨D,λ i j,(p j).q (q i j),R,λ x j,(p j).r (r x j),w.1,w.2,
          λ x i j,(p j).defined_on (r x j) (q i j)⟩ }
end

lemma upper (h : covers s l) (d : ∀ j,(A j).at_most (k j+1)) :
  (product_of A).at_most (many_max k s l) :=
begin
  intros n w, cases product_witness.1 w with p g,
  exact many_upper h (λ j,(p j).bound (d j)) n g
end

lemma lower (h : covers s l) (d : ∀ j,(A j).shatters (k j+1)) :
  (product_of A).shatters (many_min k s l) :=
begin
  cases classical.axiom_of_choice (λ j : J,@find_portion (A j) (k j+1) (d j)) with p g,
  exact product_witness.2 ⟨p,many_lower h g⟩
end

lemma dominated (d : ∀ j,(A j).at_most (k j+1)) (w : (product_of A).shatters m) :
  (tensor (λ j,universal (k j+1))).shatters m :=
begin
  cases product_witness.1 w with p g,
  have v : ∀ j,simulates (universal (k j+1)) (p j).class_of :=
    λ j,universal_all ((p j).bound (d j)),
  exact (simulates.tensor v).shatters g
end

def examples (k : J → ℕ) (m : ℕ) :=
  ∃ A : J → partial_family, (∀ j,(A j).to_family.finite ∧
    (A j).to_family.inhabited ∧ (A j).dim (k j+1)) ∧ (product_of A).dim m

lemma total_product (F : J → family) :
  product_of (λ j,totalize (F j)) = totalize (tensor F) :=
begin
  change partial_family.mk (tensor F) (λ _ _,∀ _ : J,true) =
         partial_family.mk (tensor F) (λ _ _,true),
  have e : (∀ _ : J,true) = true := propext ⟨λ _,trivial,λ _ _,trivial⟩,
  rw e
end

theorem spectrum (h : covers s l) (d : ∀ j,k j ≤ k s) (m : ℕ) :
  (∀ A : J → partial_family, (∀ j,(A j).dim (k j+1)) →
    (product_of A).dim m → many_range k s l m) ∧
  (many_range k s l m → examples k m) :=
begin
  split,
  { intros A g c, exact ⟨c.2 _ (lower h (λ j,(g j).1)),upper h (λ j,(g j).2) _ c.1⟩ },
  { intro t, cases (many_spectrum h d m).2 t with F g,
    refine ⟨λ j,totalize (F j),λ j,⟨(g.1 j).1,(g.1 j).2.1,all_dim (g.1 j).2.2⟩,_⟩,
    rw total_product, exact all_dim g.2 }
end

end partial_family
end ds
