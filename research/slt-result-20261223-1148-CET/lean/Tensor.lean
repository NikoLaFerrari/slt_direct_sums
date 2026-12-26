/-
An arbitrary finite list of factors, plus one distinguished final
factor. Coordinate and label types may depend on the factor.
-/
import .Spectrum
noncomputable theory
namespace ds
open binary
variables {J D R : Type} {F : J → family}

def tensor (F : J → family) : family :=
{ X := Π j, (F j).X,
  Y := Π j, (F j).Y,
  H := Π j, (F j).H,
  val := λ f x j, (F j).val (f j) (x j) }

def covers (star : J) (l : list J) : Prop :=
  simple l ∧ star ∉ l ∧ ∀ j, j = star ∨ j ∈ l

def many_max (k : J → ℕ) (star : J) (l : list J) :=
  total l (λ j,k j * 2 + 1) + (k star + 1)

lemma covers.enum {l : list J} {star : J} (h : covers star l) : size J (l.length+1) :=
  ⟨star :: l,⟨h.2.1,h.1⟩,h.2.2,rfl⟩

lemma covers.exists (fin : listed J) (star : J) : ∃ l, covers star l :=
begin
  cases fin.size with n hn, cases hn with l hl,
  refine ⟨keep (λ j,j ≠ star) l,hl.1.keep _,_,_⟩,
  { intro hs, exact (kept.1 hs).2 rfl },
  { intro j, by_cases eq : j = star, { exact or.inl eq },
    { exact or.inr (kept.2 ⟨hl.2.1 _,eq⟩) } }
end

def still (F : J → family) (q : D → (tensor F).X) (r : R → (tensor F).H)
  (star : J) (l : list J) :=
  ∀ j, j ≠ star → j ∉ l → ∀ x y i,
    (F j).val (r x j) (q i j) = (F j).val (r y j) (q i j)

lemma last_bound {s : J} {k : ℕ} (d : (F s).at_most k)
  {q : D → (tensor F).X} {r : R → (tensor F).H} {m : ℕ}
  (idx : size D m) (c : cube ((tensor F).trace q r)) (held : still F q r s []) :
  m ≤ k :=
begin
  apply d, refine ⟨D,λ i,q i s,R,λ x,r x s,idx,c.1,c.2.1,_⟩,
  intros x i, cases c.2.2 x i with y hy,
  refine ⟨y,_,_⟩,
  { intro eq, apply hy.1, funext j, by_cases js : j = s,
    { subst j, exact eq },
    { exact held j js (λ h,h) y x i } },
  { intros u ne, have e := congr_fun (hy.2 u ne) s, exact e }
end

lemma many_upper_step {s : J} {k : J → ℕ} (d : ∀ j,(F j).at_most (k j+1))
  (l : list J) :
  ∀ (D R : Type) (q : D → (tensor F).X) (r : R → (tensor F).H) (m : ℕ),
    size D m → cube ((tensor F).trace q r) → still F q r s l → m ≤ many_max k s l :=
begin
  induction l with j l ih,
  { intros D R q r m idx c held, unfold many_max, rw [total,nat.zero_add],
    exact last_bound (d s) idx c held },
  intros D R q r m idx c held,
  cases idx with is hi,
  let f := (F j).trace (λ i,q i j) (λ x,r x j),
  cases @sparse D R (k j+1) (F j) (λ i,q i j) (λ x,r x j) (d j) (nat.succ_pos _)
    is hi.1 hi.2.1 c.1 c.2.1 with x hx,
  have moves : number is (active f x) ≤ k j * 2 + 1,
  { have e : (k j+1)*2 = (k j * 2+1).succ := nat.succ_mul _ _,
    rw e at hx, exact nat.le_of_lt_succ hx },
  let rest := keep (λ i,¬active f x i) is,
  let A := {i : D // i ∈ rest}, let S := {y : R // f y = f x},
  let q' : A → (tensor F).X := λ i,q i.val,
  let r' : S → (tensor F).H := λ y,r y.val,
  have cube' : cube ((tensor F).trace q' r'),
  { refine ⟨c.1.sub _,⟨⟨x,rfl⟩⟩,_⟩,
    intros y i, cases c.2.2 y.val i.val with z hz,
    have off : same_off i.val (f z) (f y.val),
    { intros u ne, have e := congr_fun (hz.2 u ne) j, exact e },
    have fix : f z i.val = f y.val i.val,
    { by_contra changed, have inactive : ¬active f x i.val := (kept.1 i.property).2,
      apply inactive, refine ⟨z,_⟩, rw ←y.property, exact ⟨changed,off⟩ },
    have eq : f z = f y.val,
    { funext u, by_cases e : u = i.val, { subst u, exact fix }, { exact off u e } },
    exact ⟨⟨z,eq.trans y.property⟩,hz.1,λ u ne,hz.2 _ (λ e,ne (subtype.eq e))⟩ },
  have frozen : still F q' r' s l,
  { intros p ne no u v i, by_cases eq : p = j,
    { subst p, have e := congr_fun (u.property.trans v.property.symm) i.val, exact e },
    { exact held p ne (λ h,no (or.resolve_left h eq)) _ _ _ } },
  have sub := ih A S q' r' rest.length (hi.1.keep _).elements cube' frozen,
  rw [←hi.2.2,←total_split is (active f x)], unfold many_max, rw [total,nat.add_assoc],
  exact nat.add_le_add moves sub
end

theorem many_upper {s : J} {l : list J} {k : J → ℕ} (h : covers s l)
  (d : ∀ j,(F j).at_most (k j+1)) : (tensor F).at_most (many_max k s l) :=
begin
  intros n c, cases c with D c, cases c with q c, cases c with R c, cases c with r c,
  exact many_upper_step d l D R q r n c.1 c.2
    (λ j ne no,false.elim (no (or.resolve_left (h.2.2 j) ne)))
end

end ds
