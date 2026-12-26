/-
Functions of at most a positions span all binary row functions when the
table has distinct rows and ordinary DS dimension at most a.
-/
import .BinarySpan
import .Count
noncomputable theory
namespace ds
namespace binary
local attribute [instance] classical.prop_decidable
variables {D R Y : Type} {a : ℕ}

def view (t : R → D → Y) (l : list D) (x : R) (i : {j : D // j ∈ l}) := t x i.val

lemma view_eq {t : R → D → Y} {l : list D} {x y : R} :
  view t l x = view t l y ↔ ∀ i ∈ l, t x i = t y i :=
  ⟨λ h i hi, by have e := congr_fun h ⟨i,hi⟩; exact e,λ h,funext (λ i,h _ i.property)⟩

lemma view_sub {t : R → D → Y} {l m : list D} {x y : R}
  (sub : ∀ i ∈ m, i ∈ l) (h : view t l x = view t l y) :
  view t m x = view t m y :=
  view_eq.2 (λ i hi,view_eq.1 h i (sub i hi))

lemma removed {l : list D} (s : simple l) {i : D} (hi : i ∈ l) :
  (keep (λ j,j ≠ i) l).length < l.length :=
begin
  cases smaller_list hi with t ht,
  rw ←ht.1, apply nat.lt_succ_of_le, apply (s.keep _).le,
  exact λ j hj,ht.2.1 j (kept.1 hj).1 (kept.1 hj).2
end

/-- If all indicators except possibly one in a fiber are generated,
    their sum and the coarser indicator generate the last one too. -/
lemma missing {A B : Type} {s : list (vec R)} {g : R → A} {k : R → B}
  (fin : listed R) (sub : ∀ x y, k x = k y → g x = g y)
  {x : R} (yes : lin s (cell g x)) (no : ¬lin s (cell k x)) :
  ∃ y : R, g y = g x ∧ k y ≠ k x ∧ ¬lin s (cell k y) :=
begin
  by_contra absent,
  let f := add (cell g x) (cell k x),
  have cf : depends k f,
  { intros u v h, dsimp only [f,add], rw [cell_fixed g x u v (sub u v h),cell_fixed k x u v h] },
  have ok : lin s f,
  { apply by_cells fin _ cf,
    intros y hy, dsimp only [f,add] at hy, by_cases eq : k y = k x,
    { rw [cell_fixed _ _ _ _ eq, cell_fixed g _ _ _ (sub y x eq),cell_here,cell_here] at hy, cases hy },
    by_cases h : g y = g x,
    { by_contra fail, exact absent ⟨y,h,eq,fail⟩ },
    { rw [cell_off eq,cell_off h] at hy, cases hy } },
  exact no ((cancel (cell g x) (cell k x)) ▸ lin.plus ok yes)
end

def cheap (t : R → D → Y) (a : ℕ) (f : vec R) :=
  ∃ l : list D, l.length ≤ a ∧ depends (view t l) f

def missing_at (t : R → D → Y) (l : list D) (s : list (vec R)) (x : R) :=
  ¬lin s (cell (view t l) x)

lemma failure_cube {t : R → D → Y} {s : list (vec R)} {l : list D} {x : R}
  (fin : listed R) (bad : missing_at t l s x)
  (short : ∀ i ∈ l, ∀ y, lin s (cell (view t (keep (λ j,j ≠ i) l)) y)) :
  cube (λ (z : {y : R // missing_at t l s y}) (i : {j : D // j ∈ l}), t z.val i.val) :=
begin
  refine ⟨fin.sub _,⟨⟨x,bad⟩⟩,_⟩,
  intros z i, let m := keep (λ j,j ≠ i.val) l,
  have sub : ∀ u v, view t l u = view t l v → view t m u = view t m v :=
    λ u v, view_sub (λ j hj,(kept.1 hj).1),
  cases missing fin sub (short _ i.property z.val) z.property with y hy,
  refine ⟨⟨y,hy.2.2⟩,_,_⟩,
  { intro he, apply hy.2.1, apply view_eq.2,
    intros j hj, by_cases eq : j = i.val,
    { subst j, exact he },
    { exact view_eq.1 hy.1 _ (kept.2 ⟨hj,eq⟩) } },
  { intros j ne, change t y j.val = t z.val j.val, exact view_eq.1 hy.1 _ (kept.2 ⟨j.property,λ eq,ne (subtype.eq eq)⟩) }
end

end binary
end ds
namespace ds
namespace binary
variables {D R Y : Type} {a : ℕ} {F : family} {q : D → F.X} {r : R → F.H}

theorem cylinders (dim : F.at_most a) (fin : listed R)
  {s : list (vec R)} (gens : ∀ f, cheap (F.trace q r) a f → lin s f)
  {l : list D} (ok : simple l) : ∀ x, lin s (cell (view (F.trace q r) l) x) :=
begin
  let t := F.trace q r,
  have aux : ∀ n : ℕ, ∀ m : list D, simple m → m.length = n →
    ∀ x, lin s (cell (view t m) x),
  { intro n, induction n using nat.strong_induction_on with n ih,
    intros m h len x, by_cases small : m.length ≤ a,
    { exact gens _ ⟨m,small,cell_fixed _ _⟩ },
    { by_contra fail,
      have short : ∀ i ∈ m, ∀ y, lin s (cell (view t (keep (λ j,j ≠ i) m)) y),
      { intros i hi, apply ih _ _ _ (h.keep _) rfl, rw ←len, exact removed h hi },
      have bad : missing_at t m s x := fail,
      have cube' := failure_cube fin bad short,
      exact small (dim m.length ⟨{j : D // j ∈ m},λ j,q j.val,
        {y : R // missing_at t m s y},λ y,r y.val,h.elements,cube'⟩) } },
  exact aux _ l ok rfl
end

lemma rich (dim : F.at_most a) (fd : listed D) (fr : listed R)
  (inj : function.injective (F.trace q r)) :
  ∀ s : list (vec R), (∀ f, cheap (F.trace q r) a f → lin s f) → spans s :=
begin
  intros s gens f, cases fd.size with n hn, cases hn with l hl,
  apply @by_cells R _ s (view (F.trace q r) l) fr f,
  { intros x y h, apply congr_arg f, apply inj, funext i, exact view_eq.1 h i (hl.2.1 i) },
  { exact λ x hx,cylinders dim fr gens hl.1 x }
end

/-- At most N generators, including the constant one, suffice. -/
theorem generate (dim : F.at_most a) (fd : listed D) {xs : list R}
  (cover : ∀ x, x ∈ xs) (ne : nonempty R) (inj : function.injective (F.trace q r)) :
  ∃ l : list (vec R), l.length.succ ≤ xs.length ∧ 
    (∀ f ∈ l, cheap (F.trace q r) a f) ∧ spans (one :: l) :=
begin
  let x := classical.choice ne,
  have start : spans (xs.map dot ++ []) := by rw list.append_nil; exact dot_spans cover,
  have esc : ¬ lin [] (one : vec R),
  { intro h, have g : one x = ff := h.vanish (λ f hf,false.elim hf), cases g },
  cases (start one).exchange esc with u hu,
  cases complete _ (rich dim fd ⟨xs,cover⟩ inj) u [one] (λ f,hu.2 f (start f)) with l hl,
  refine ⟨l,_,hl.2.1,hl.2.2⟩,
  have e := hu.1, rw list.length_map at e, rw ←e, exact nat.succ_le_succ hl.1
end

end binary
end ds
