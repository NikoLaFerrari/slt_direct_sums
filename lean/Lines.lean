/-
Count active rows along one input. Each nontrivial line has at most
twice as many points as nonrepresentatives, and at most one generator
is needed for each line's constant functions.
-/
import .Cylinders
noncomputable theory
namespace ds
namespace binary
local attribute [instance] classical.prop_decidable
variables {D R Y : Type}

def line (t : R → D → Y) (i : D) (x : R) (j : {j : D // j ≠ i}) := t x j.val
def active (t : R → D → Y) (x : R) (i : D) := ∃ y, move (t x) (t y) i

lemma line_eq {t : R → D → Y} {x y : R} {i : D} :
  line t i x = line t i y ↔ same_off i (t x) (t y) :=
  ⟨λ h j hj, by have e := congr_fun h ⟨j,hj⟩; exact e,λ h,funext (λ j,h _ j.property)⟩

lemma section_of {A : Type} (k : R → A) :
  ∃ r : R → R, (∀ x, k (r x) = k x) ∧ (∀ x y, k x = k y → r x = r y) :=
begin
  let L := {a : A // ∃ x, k x = a},
  let f : L → R := λ a,classical.some a.property,
  let c : R → L := λ x,⟨k x,x,rfl⟩,
  refine ⟨λ x,f (c x),λ x,classical.some_spec (c x).property,_⟩,
  intros x y he, exact congr_arg f (show c x = c y, from subtype.eq he)
end

lemma active_count {t : R → D → Y} {i : D} {xs : list R}
  (s : simple xs) (cover : ∀ x, x ∈ xs)
  (r : R → R) (same : ∀ x y, line t i x = line t i y → r x = r y) :
  number xs (λ x,active t x i) ≤ number xs (λ x,¬r x = x) * 2 :=
begin
  let act := λ x,active t x i,
  let root := λ x,r x = x,
  let taken := keep act xs,
  let rest := keep (λ x,¬root x) xs,
  have lower : (keep (λ x,¬root x) taken).length ≤ rest.length,
  { apply ((s.keep act).keep _).le, intros x hx, exact kept.2 ⟨cover x,(kept.1 hx).2⟩ },
  have upper : (keep root taken).length ≤ rest.length,
  { have witness : ∀ x : R, ∃ y : R, act x → move (t x) (t y) i,
    { intro x, by_cases ha : act x,
      { cases ha with y hy, exact ⟨y,λ _,hy⟩ },
      { exact ⟨x,λ hx,false.elim (ha hx)⟩ } },
    cases classical.axiom_of_choice witness with f hf,
    have prop : ∀ x ∈ keep root taken, r (f x) = x ∧ f x ≠ x,
    { intros x hx, have m := hf x (kept.1 (kept.1 hx).1).2,
      refine ⟨(same _ _ (line_eq.2 m.2)).trans (kept.1 hx).2,_⟩,
      intro eq, apply m.1, rw eq },
    apply @simple.inject R R (keep root taken) rest ((s.keep act).keep root) f,
    { intros x hx y hy he, rw [←(prop x hx).1,he,(prop y hy).1] },
    { intros x hx, exact kept.2 ⟨cover _,λ he,(prop x hx).2 (he.symm.trans (prop x hx).1)⟩ } },
  change taken.length ≤ rest.length * 2,
  rw [←total_split taken root,nat.mul_succ,nat.mul_one], exact nat.add_le_add upper lower
end

lemma count_needed {A : Type} (k : R → A) {xs : list R}
  (s : simple xs) (cover : ∀ x, x ∈ xs)
  (r : R → R) (rep : ∀ x,k (r x) = k x) (same : ∀ x y,k x = k y → r x = r y)
  {l : list (vec R)} (span : spans (one :: l)) (p : vec R → Prop)
  (cost : ∀ v ∈ l, ¬p v → depends k v) :
  number xs (λ x,¬r x = x) ≤ number l p :=
begin
  let root := λ x, r x = x,
  let lines := (keep root xs).map (cell k),
  have covers : ∀ f, depends k f → lin lines f,
  { intros f hf, apply by_cells ⟨xs,cover⟩ f hf, intros x hx,
    have hr : r x ∈ keep root xs := kept.2 ⟨cover _,same _ _ (rep x)⟩,
    rw ←cell_eq (rep x), exact lin.gen (memmap (cell k) hr) },
  have all : spans (lines ++ keep p l),
  { intro f, apply (span f).transfer, intros v hv, cases hv with e hv,
    { subst v, exact (covers one (λ x y h,rfl)).right _ },
    { by_cases hp : p v,
      { exact lin.gen (list.mem_append.2 (or.inr (kept.2 ⟨hv,hp⟩))) },
      { exact (covers _ (cost v hv hp)).right _ } } },
  have m := span_length all s, rw list.length_append at m,
  change xs.length ≤ ((keep root xs).map (cell k)).length + number l p at m,
  rw [list.length_map,←total_split xs root] at m,
  exact nat.le_of_add_le_add_left m
end

end binary
end ds
namespace ds
namespace binary
variables {D R Y : Type} {t : R → D → Y} {a : ℕ}

def needed (t : R → D → Y) (i : D) (v : vec R) := ¬depends (line t i) v

lemma price {xs : list R} (s : simple xs) (cover : ∀ x,x ∈ xs)
  {l : list (vec R)} (span : spans (one :: l)) (i : D) :
  number xs (λ x,active t x i) ≤ number l (needed t i) * 2 :=
begin
  cases section_of (line t i) with r hr, cases hr with rep same,
  have eq := count_needed (line t i) s cover r rep same span (needed t i)
    (λ v hv hn,classical.by_contradiction hn),
  exact nat.le_trans (active_count s cover r same) (nat.mul_le_mul_right _ eq)
end

lemma arity {is : list D} (s : simple is) {v : vec R} (cost : cheap t a v) :
  number is (λ i,needed t i v) ≤ a :=
begin
  cases cost with l h, apply nat.le_trans _ h.1, apply (s.keep _).le,
  intros i hi, by_contra no, apply (kept.1 hi).2,
  intros x y eq, apply h.2, apply view_eq.2,
  intros j hj, exact line_eq.1 eq j (λ e,no (e ▸ hj))
end

theorem density {F : family} {q : D → F.X} {r : R → F.H}
  (dim : F.at_most a) (pos : 0 < a) {is : list D}
  (index : simple is) (all : ∀ i,i ∈ is) (fin : listed R) (ne : nonempty R)
  (inj : function.injective (F.trace q r)) :
  ∃ x : R, number is (active (F.trace q r) x) < a*2 :=
begin
  let t := F.trace q r, cases fin.size with n hn, cases hn with xs hx,
  cases generate dim ⟨is,all⟩ hx.2.1 ne inj with l hl,
  have whole : total xs (λ x,number is (active t x)) ≤ l.length*a*2,
  { rw double_count xs is (active t),
    have bound : total is (λ i,number xs (λ x,active t x i)) ≤
        total is (λ i,number l (needed t i)*2) :=
      total_le (λ i hi,price hx.1 hx.2.1 hl.2.2 i),
    apply nat.le_trans bound, rw [total_mul,double_count is l (needed t)],
    apply nat.mul_le_mul_right, rw ←total_const,
    exact total_le (λ v hv,arity index (hl.2.1 v hv)) },
  by_contra bad,
  have big : xs.length * (a*2) ≤ total xs (λ x,number is (active t x)),
  { rw ←total_const, exact total_le (λ x hx,le_of_not_gt (λ h,bad ⟨x,h⟩)) },
  have small := nat.mul_lt_mul_of_pos_right (nat.lt_of_succ_le hl.1) pos,
  have result := nat.mul_lt_mul_of_pos_right small (show 0 < 2, from dec_trivial),
  rw nat.mul_assoc xs.length at result,
  exact (not_le_of_gt result) (nat.le_trans big whole)
end

end binary
end ds
