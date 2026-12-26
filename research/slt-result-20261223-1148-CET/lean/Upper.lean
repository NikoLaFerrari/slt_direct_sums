/-
Universal upper bound for ordinary DS products. The argument follows
Wang's reduction to a low-degree row, with the density estimate proved
over the two-element field. Repetitions in a marginal trace are allowed.
-/
import .Lines
noncomputable theory
namespace ds
open binary function
variables {D R Y : Type} {a b m : ℕ} {F G : family}

lemma representatives (t : R → Y) (fin : listed R) (ne : nonempty R) :
  ∃ (S : Type) (f : S → R), listed S ∧ nonempty S ∧ injective (t ∘ f) ∧
    ∀ x : R, ∃ s, t (f s) = t x :=
begin
  let S := {v : Y // ∃ x, t x = v},
  let f : S → R := λ s,classical.some s.property,
  let c : R → S := λ x,⟨t x,x,rfl⟩,
  have ok : ∀ s, t (f s) = s.val := λ s,classical.some_spec s.property,
  refine ⟨S,f,fin.surj c _,⟨c (classical.choice ne)⟩,_,λ x,⟨c x,ok _⟩⟩,
  { exact λ s,⟨f s,subtype.eq (ok s)⟩ },
  { intros u v h, exact subtype.eq ((ok u).symm.trans (h.trans (ok v))) }
end

lemma sparse {q : D → F.X} {r : R → F.H}
  (dim : F.at_most a) (pos : 0 < a) {is : list D}
  (index : simple is) (all : ∀ i,i ∈ is) (fin : listed R) (ne : nonempty R) :
  ∃ x : R, number is (active (F.trace q r) x) < a*2 :=
begin
  let t := F.trace q r,
  cases representatives t fin ne with S h, cases h with f h,
  have one := @density D S a F q (r ∘ f) dim pos is index all h.1 h.2.1 h.2.2.1,
  cases one with x hx, refine ⟨f x,nat.lt_of_le_of_lt (number_mono _) hx⟩,
  intros i hi ha, cases ha with y hy,
  cases h.2.2.2 y with z hz, refine ⟨z,_⟩, change move (t (f x)) (t (f z)) i,
  rw hz, exact hy
end

lemma frozen {q : D → (F.product G).X} {r : R → (F.product G).H}
  (h : cube ((F.product G).trace q r)) {is : list D} (ok : simple is)
  (x : R) (off : ∀ i ∈ is,
    ¬active (F.trace (λ j,(q j).1) (λ y,(r y).1)) x i) :
  G.shatters is.length :=
begin
  let f := F.trace (λ j,(q j).1) (λ y,(r y).1),
  let g := G.trace (λ j,(q j).2) (λ y,(r y).2),
  let S := {y : R // f y = f x}, let A := {i : D // i ∈ is},
  refine ⟨A,λ i,(q i.val).2,S,λ y,(r y.val).2,ok.elements,
    h.1.sub _,⟨⟨x,rfl⟩⟩,_⟩,
  intros y i, cases h.2.2 y.val i.val with z hz,
  have other : same_off i.val (f z) (f y.val) :=
    λ j ne,congr_arg prod.fst (hz.2 j ne),
  have fix : f z i.val = f y.val i.val,
  { by_contra changed, apply off _ i.property,
    refine ⟨z,_⟩, change move (f x) (f z) i.val, rw ←y.property, exact ⟨changed,other⟩ },
  have eq : f z = f y.val,
  { funext j, by_cases e : j = i.val,
    { subst j, exact fix }, { exact other j e } },
  refine ⟨⟨z,eq.trans y.property⟩,_,_⟩,
  { intro he, exact hz.1 (paired_eq fix he) },
  { intros j ne, exact congr_arg prod.snd (hz.2 j.val (λ e,ne (subtype.eq e))) }
end

lemma upper_left (d : F.at_most a) (e : G.at_most b) (pos : 0 < a)
  (h : (F.product G).shatters m) : m < a*2+b :=
begin
  cases h with D h, cases h with q h, cases h with R h, cases h with r h,
  cases h with idx c, cases idx with is hi,
  let t := F.trace (λ j,(q j).1) (λ y,(r y).1),
  cases @sparse D R a F (λ j,(q j).1) (λ y,(r y).1) d pos is hi.1 hi.2.1 c.1 c.2.1 with x hx,
  have snd := e _ (frozen c (hi.1.keep (λ i,¬active t x i)) x (λ i h,(kept.1 h).2)),
  rw [←hi.2.2,←total_split is (active t x)],
  exact nat.lt_of_lt_of_le (nat.add_lt_add_right hx _) (nat.add_le_add_left snd _)
end

end ds
namespace ds
variables {a b m : ℕ} {F G : family}

lemma shatters_flip (h : (F.product G).shatters m) : (G.product F).shatters m :=
begin
  cases h with D h, cases h with q h, cases h with R h, cases h with r h,
  refine ⟨D,λ i,((q i).2,(q i).1),R,λ x,((r x).2,(r x).1),h.1,
     h.2.bijective_labels _⟩,
  intros x y i,
  split; intro e; exact paired_eq (congr_arg prod.snd e) (congr_arg prod.fst e)
end

lemma upper_left_succ (d : F.at_most (a+1)) (e : G.at_most (b+1))
  (h : (F.product G).shatters m) : m ≤ (a+1)+(b+1)+a :=
begin
  have sm := upper_left d e (nat.succ_pos a) h,
  have eq : (a+1)*2+(b+1) = ((a+1)+(b+1)+a).succ,
  { rw [nat.mul_succ,nat.mul_one,nat.add_right_comm (a+1) (a+1),nat.add_succ] },
  rw eq at sm, exact nat.le_of_lt_succ sm
end

/-- Wang's upper bound. The two positive dimensions are a+1 and b+1. -/
theorem product_upper (d : F.at_most (a+1)) (e : G.at_most (b+1)) :
  (F.product G).at_most ((a+1)+(b+1)+min a b) :=
begin
  intros n h, cases @nat.le_total a b with le le,
  { rw min_eq_left le, exact upper_left_succ d e h },
  { rw [min_eq_right le,nat.add_comm (a+1) (b+1)],
    exact upper_left_succ e d (shatters_flip h) }
end

end ds
