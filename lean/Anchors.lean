/-
Universal lower bounds. A product witness may keep one marginal
witness, or place two witnesses side by side using constant inputs.
Fixing a position of a pseudocube supplies a constant input at cost one.
-/
import .Maximum
noncomputable theory
namespace ds
variables {D R Y : Type} {F G : family} {a b m n : ℕ}

lemma size.choose {A : Type} (h : size A (n+1)) : nonempty A :=
begin
  cases h with l h, cases l with x l, { cases h.2.2 }, { exact ⟨x⟩ }
end

lemma size.without {A : Type} (h : size A (n+1)) (a : A) :
  size {x : A // x ≠ a} n :=
begin
  cases h with l h,
  have eq : number l (λ x,x = a) = 1,
  { have same : size {x : A // x = a} 1,
    { refine size_unit.of_bij (λ _,⟨a,rfl⟩) _ _,
      { intros x y he, cases x, cases y, refl },
      { intro x, exact ⟨(),subtype.eq x.property.symm⟩ } },
    have d := h.1.count h.2.1 (λ x,x = a),
    exact nat.le_antisymm (d.le same id (λ x y h,h)) (same.le d id (λ x y h,h)) },
  have m := total_split l (λ x,x = a),
  rw [h.2.2,eq,nat.add_comm] at m,
  have k := nat.add_right_cancel m, 
  have d := h.1.count h.2.1 (λ x,¬ x = a),
  rw k at d, exact d
end

def pinned (F : family) (m : ℕ) :=
  ∃ (D : Type) (q : D → F.X) (R : Type) (r : R → F.H) (i : F.X),
    size D m ∧ cube (F.trace q r) ∧ ∀ x y, F.val (r x) i = F.val (r y) i

lemma pin (h : F.shatters (m+1)) : pinned F m :=
begin
  cases h with D h, cases h with q h, cases h with R h, cases h with r h,
  let i := classical.choice h.1.choose, let u := classical.choice h.2.2.1,
  let t := F.trace q r, let S := {x : R // t x i = t u i},
  refine ⟨{j : D // j ≠ i},λ j,q j.val,S,λ y,r y.val,q i,h.1.without i,
       ⟨h.2.1.sub _,⟨⟨u,rfl⟩⟩,_⟩,λ x y,x.property.trans y.property.symm⟩,
  intros x j, cases h.2.2.2 x.val j.val with y hy,
  have fy := (hy.2 i (ne.symm j.property)).trans x.property,
  exact ⟨⟨y,fy⟩,hy.1,λ k ne,hy.2 _ (λ e,ne (subtype.eq e))⟩
end

lemma use_anchor (c : anchor F) (h : F.shatters m) : pinned F m :=
begin
  cases c with i hi, cases h with D h, cases h with q h,
  cases h with R h, cases h with r h,
  exact ⟨D,q,R,r,i,h.1,h.2,λ x y,hi _ _⟩
end

def juxtapose {T : Type} (q : D → F.X) (s : T → G.X) (a : F.X) (b : G.X) :
  D ⊕ T → (F.product G).X
| (sum.inl i) := (q i,b)
| (sum.inr j) := (a,s j)

lemma combine (h : pinned F a) (k : pinned G b) : (F.product G).shatters (a+b) :=
begin
  cases h with D h, cases h with q h, cases h with R h, cases h with r h, cases h with i h,
  cases k with T k, cases k with s k, cases k with S k, cases k with t k, cases k with j k,
  let x := classical.choice h.2.1.2.1, let y := classical.choice k.2.1.2.1,
  refine ⟨D ⊕ T,juxtapose q s i j,R × S,λ z,(r z.1,t z.2),h.1.sum k.1,
     h.2.1.1.prod k.2.1.1,⟨(x,y)⟩,_⟩,
  intros z u, cases u with d w,
  { cases h.2.1.2.2 z.1 d with e he,
    refine ⟨(e,z.2),λ eq,he.1 (congr_arg prod.fst eq),_⟩,
    intros v ne, cases v with d' w',
    { exact paired_eq (he.2 d' (λ eq,ne (congr_arg sum.inl eq))) rfl },
    { exact paired_eq (h.2.2 e z.1) rfl } },
  { cases k.2.1.2.2 z.2 w with e he,
    refine ⟨(z.1,e),λ eq,he.1 (congr_arg prod.snd eq),_⟩,
    intros v ne, cases v with d' w',
    { exact paired_eq rfl (k.2.2 e z.2) },
    { exact paired_eq rfl (he.2 w' (λ eq,ne (congr_arg sum.inr eq))) } }
end

lemma positive_family (h : F.shatters (m+1)) : F.inhabited :=
begin
  cases h with D h, cases h with q h, cases h with R h, cases h with r h,
  exact ⟨⟨q (classical.choice h.1.choose)⟩,⟨r (classical.choice h.2.2.1)⟩⟩
end

lemma one_factor (h : F.shatters a) (g : G.inhabited) : (F.product G).shatters a :=
begin
  cases h with D h, cases h with q h, cases h with R h, cases h with r h,
  refine ⟨D,λ d,(q d,classical.choice g.1),R,λ x,(r x,classical.choice g.2),h.1,
    h.2.bijective_labels _⟩,
  intros x y i, exact ⟨λ e,paired_eq e rfl,λ e,congr_arg prod.fst e⟩
end

def low (a b : ℕ) := max (max (a+1) (b+1)) (a+b)

lemma max_of_shatters (h : F.shatters a) (k : F.shatters b) : F.shatters (max a b) :=
begin
  cases @nat.le_total a b with m m,
  { rw max_eq_right m, exact k }, { rw max_eq_left m, exact h }
end

lemma product_lower (h : F.shatters (a+1)) (k : G.shatters (b+1)) :
  (F.product G).shatters (low a b) :=
  max_of_shatters (max_of_shatters (one_factor h (positive_family k))
    (shatters_flip (one_factor k (positive_family h)))) (combine (pin h) (pin k))

end ds
