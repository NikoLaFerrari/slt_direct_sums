/-
Adjoining one free bit. If the opposite factor has an anchor it
supports a new product position. For the upper bound we need only
an anchor in the factor being extended.
-/
import .SharpSquare
noncomputable theory
namespace ds
variables {D R Y : Type} {a b m n : ℕ}

lemma small_exception {p : D → Prop} (d : size D m)
  (one : ∀ i j, p i → p j → i = j)
  (small : ∀ k, size {x : D // ¬p x} k → k ≤ n) : m ≤ n + 1 :=
begin
  cases d with l h,
  have hb : number l p ≤ 1 :=
    (h.1.count h.2.1 p).le size_unit (λ _,()) (λ i j eq,subtype.eq (one _ _ i.property j.property)),
  have hg := small _ (h.1.count h.2.1 (λ i,¬p i)),
  rw [←h.2.2,←total_split l p,nat.add_comm n 1], exact nat.add_le_add hb hg
end

def append_bit (t : R → D → Y) (w : R × bool) : option D → Y ⊕ bool
| none := sum.inr w.2
| (some j) := sum.inl (t w.1 j)

lemma add_boolean {t : R → D → Y} (h : cube t) : cube (append_bit t) :=
begin
  cases h.2.1 with x,
  refine ⟨h.1.prod listed_bool,⟨(x,ff)⟩,_⟩,
  intros w i, cases i with i,
  { refine ⟨(w.1,bnot w.2),λ e,bool_other _ (sum.inr.inj e),_⟩,
    intros j ne, cases j, { exact false.elim (ne rfl) }, { refl } },
  { cases h.2.2 w.1 i with y hy,
    refine ⟨(y,w.2),λ e,hy.1 (sum.inl.inj e),_⟩,
    intros j ne, cases j with j,
    { refl },
    { exact congr_arg sum.inl (hy.2 _ (λ eq,ne (congr_arg some eq))) } }
end

namespace family
variables (F : family)

def val_bit (h : F.H × bool) : option F.X → F.Y ⊕ bool
| none := sum.inr h.2
| (some i) := sum.inl (F.val h.1 i)

def adjoin : family := ⟨option F.X,F.Y ⊕ bool,F.H × bool,F.val_bit⟩

lemma adjoin_finite (h : F.finite) : F.adjoin.finite :=
  ⟨h.1.opt,h.2.1.sum listed_bool,h.2.2.prod listed_bool⟩

lemma adjoin_inhabited (h : F.inhabited) : F.adjoin.inhabited :=
  ⟨⟨none⟩,⟨(classical.choice h.2,ff)⟩⟩

lemma adjoin_anchor (h : anchor F) : anchor F.adjoin :=
begin
  cases h with i hi, exact ⟨some i,λ x y,congr_arg sum.inl (hi x.1 y.1)⟩
end

lemma adjoin_witness (h : F.shatters m) : F.adjoin.shatters (m+1) :=
begin
  cases h with D h, cases h with q h, cases h with R h, cases h with r h,
  refine ⟨option D,option.map q,R × bool,λ x,(r x.1,x.2),h.1.opt,
    (add_boolean h.2).bijective_labels _⟩,
  intros u v i, cases i; exact iff.rfl
end

def collapse (x : F.X) : option F.X → F.X
| none := x
| (some y) := y

lemma adjoin_bound (e : nonempty F.X) (d : F.at_most m) : F.adjoin.at_most (m+1) :=
begin
  intros n h, cases h with D h, cases h with q h, cases h with R h, cases h with r h,
  let good := {i : D // ¬q i = none}, let a := classical.choice e,
  refine @small_exception D n m (λ i,q i = none) h.1
    (λ i j x y,h.2.injective (x.trans y.symm)) _,
  intros k hk, apply d,
  let m := λ i : good,F.collapse a (q i.val),
  let f := λ x : R,(r x).1,
  refine ⟨good,m,R,f,hk,(h.2.restrict (λ i : good,i.val) (λ i j e,subtype.eq e)).bijective_labels _⟩,
  intros x y i,
  have eq : q i.val = some (m i),
  { have ne := i.property, change q i.val = some (F.collapse a (q i.val)),
    cases hz : q i.val with u, { exact false.elim (ne hz) }, { refl } },
  change F.val_bit (r x) (q i.val) = F.val_bit (r y) (q i.val) ↔ _,
  rw eq, exact ⟨λ h,sum.inl.inj h,λ h,congr_arg sum.inl h⟩
end

lemma adjoin_dim (e : nonempty F.X) (d : F.dim m) : F.adjoin.dim (m+1) :=
  ⟨F.adjoin_witness d.1,F.adjoin_bound e d.2⟩

end family
end ds
namespace ds
variables {D : Type} {F G : family} {m : ℕ}

def added_positions (a : G.X) (q : D → (F.product G).X) : option D → (F.adjoin.product G).X
| none := (none,a)
| (some j) := (some (q j).1,(q j).2)

lemma add_product_witness (e : anchor G) (w : (F.product G).shatters m) :
  (F.adjoin.product G).shatters (m+1) :=
begin
  cases e with a ha,
  cases w with D h, cases h with q h, cases h with R h, cases h with r h,
  refine ⟨option D,added_positions a q,R × bool,λ x,(((r x.1).1,x.2),(r x.1).2),
    h.1.opt,(add_boolean h.2).bijective_labels _⟩,
  intros x y i, cases i with i,
  { split,
    { intro eq, exact paired_eq (congr_arg sum.inr (sum.inr.inj eq)) (ha _ _) },
    { intro eq, have u := congr_arg prod.fst eq, exact congr_arg sum.inr (sum.inr.inj u) } },
  { split,
    { intro eq, have pr := sum.inl.inj eq,
      exact paired_eq (congr_arg sum.inl (congr_arg prod.fst pr)) (congr_arg prod.snd pr) },
    { intro eq, have pr := congr_arg prod.fst eq,
      exact congr_arg sum.inl (paired_eq (sum.inl.inj pr) (congr_arg prod.snd eq)) } }
end

def alone (q : D → (F.adjoin.product G).X) (i : D) : Prop :=
  (q i).1 = none ∧ ∀ j, (q j).1 = none → j = i

def reduced (a : F.X) (q : D → (F.adjoin.product G).X)
  (i : {j : D // ¬alone q j}) : (F.product G).X :=
  (F.collapse a (q i.val).1,(q i.val).2)

lemma add_product_bound (e : anchor F) (bound : (F.product G).at_most m) :
  (F.adjoin.product G).at_most (m+1) :=
begin
  cases e with a ha,
  intros n h, cases h with D h, cases h with q h, cases h with R h, cases h with r h,
  refine small_exception h.1 (λ i j (x : alone q i) (y : alone q j), y.2 _ x.1) _,
  let good := {j : D // ¬alone q j},
  let f := λ x : R, ((r x).1.1,(r x).2),
  let t := (F.product G).trace (reduced a q) f,
  let w := (F.adjoin.product G).trace q r,
  have carry : ∀ x y (i : good), w x i.val = w y i.val → t x i = t y i,
  { intros x y i same,
    change (F.val_bit (r x).1 (q i.val).1,_) = (F.val_bit (r y).1 (q i.val).1,_) at same,
    have snd := congr_arg prod.snd same, have fst := congr_arg prod.fst same,
    apply paired_eq _ snd,
    change F.val (r x).1.1 (F.collapse a (q i.val).1) =
           F.val (r y).1.1 (F.collapse a (q i.val).1),
    cases eq : (q i.val).1 with u,
    { exact ha _ _ },
    { rw eq at fst, exact sum.inl.inj fst } },
  intros k hk, apply bound,
  refine ⟨good,reduced a q,R,f,hk,h.2.1,h.2.2.1,_⟩,
  intros x i, cases h.2.2.2 x i.val with y hy,
  refine ⟨y,_,λ j ne,carry _ _ _ (hy.2 _ (λ eq,ne (subtype.eq eq)))⟩,
  intro same, apply hy.1,
  have fst := congr_arg prod.fst same, have snd := congr_arg prod.snd same,
  apply paired_eq _ snd,
  change F.val_bit (r y).1 (q i.val).1 = F.val_bit (r x).1 (q i.val).1,
  change F.val (r y).1.1 (F.collapse a (q i.val).1) =
         F.val (r x).1.1 (F.collapse a (q i.val).1) at fst,
  cases eq : (q i.val).1 with u,
  { by_contra changed, apply i.property, refine ⟨eq,_⟩,
    intros j hj, by_contra ne, apply changed,
    have fixed := congr_arg prod.fst (hy.2 j ne),
    change F.val_bit (r y).1 (q j).1 = F.val_bit (r x).1 (q j).1 at fixed,
    rw hj at fixed, exact fixed },
  { rw eq at fst, exact congr_arg sum.inl fst }
end

lemma add_product_dim (a : anchor F) (b : anchor G) (h : (F.product G).dim m) :
  (F.adjoin.product G).dim (m+1) :=
  ⟨add_product_witness b h.1,add_product_bound a h.2⟩

end ds
