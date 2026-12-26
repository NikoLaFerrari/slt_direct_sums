/-
Attaining the two values below the sum. A useful occurrence on one
side must be unique there, and at that input the label must vary.
-/
import .Anchors
noncomputable theory
namespace ds
variables {A B D R : Type} {a b k n m : ℕ} {F G : family}

def single (q : D → A) (i : D) : Prop := ∀ j, q j = q i → j = i
def useful (F : family) (q : D → F.X) (i : D) : Prop :=
  single q i ∧ ∃ x y, F.val x (q i) ≠ F.val y (q i)

lemma must_use {q : D → (F.product G).X} {r : R → (F.product G).H}
  (c : cube ((F.product G).trace q r)) (i : D) :
  useful F (λ j,(q j).1) i ∨ useful G (λ j,(q j).2) i :=
begin
  let x := classical.choice c.2.1, cases c.2.2 x i with y hy,
  by_cases eq : F.val (r y).1 (q i).1 = F.val (r x).1 (q i).1,
  { have ne : G.val (r y).2 (q i).2 ≠ G.val (r x).2 (q i).2 :=
      λ e,hy.1 (paired_eq eq e),
    refine or.inr ⟨_,(r y).2,(r x).2,ne⟩,
    intros j hj, by_contra off, apply ne,
    change (q j).2 = (q i).2 at hj, rw ←hj, exact congr_arg prod.snd (hy.2 j off) },
  { refine or.inl ⟨_,(r y).1,(r x).1,eq⟩,
    intros j hj, by_contra off, apply eq,
    change (q j).1 = (q i).1 at hj, rw ←hj, exact congr_arg prod.fst (hy.2 j off) }
end

lemma count_product {q : D → (F.product G).X} {r : R → (F.product G).H}
  (c : cube ((F.product G).trace q r)) (d : size D m)
  (u : ∀ k, size {i : D // useful F (λ j,(q j).1) i} k → k ≤ a)
  (v : ∀ k, size {i : D // useful G (λ j,(q j).2) i} k → k ≤ b) : m ≤ a+b :=
begin
  let p := useful F (λ j,(q j).1), let t := useful G (λ j,(q j).2),
  cases d with l h, rw [←h.2.2,←total_split l p], apply nat.add_le_add (u _ (h.1.count h.2.1 p)),
  apply nat.le_trans _ (v _ (h.1.count h.2.1 t)), 
  exact number_mono (λ i hi he, or.resolve_left (must_use c i) he)
end

lemma repeated (s : size F.X (a+1)) (d : size D m) (large : a+1 < m)
  (q : D → F.X) (e : size {i : D // useful F q i} k) : k ≤ a :=
begin
  have dup : ∃ i j, q i = q j ∧ i ≠ j,
  { by_contra bad, apply not_le_of_gt large, apply d.le s q,
    intros i j eq, by_contra ne, exact bad ⟨i,j,eq,ne⟩ },
  cases dup with i dup, cases dup with j dup,
  have no : ∀ x : {t : D // useful F q t}, q x.val ≠ q i,
  { intros x eq, exact dup.2 ((x.property.1 _ eq.symm).trans
      (x.property.1 _ (dup.1.symm.trans eq.symm)).symm) },
  apply e.le (s.without (q i)) (λ x,⟨q x.val,no x⟩),
  intros x y he, have hz := congr_arg subtype.val he, exact subtype.eq (y.property.1 _ hz)
end

def bits (A : Type) : family := ⟨A,bool,A → bool,λ f,f⟩
def read_with_blank (f : A → bool) : option A → bool
| none := ff
| (some i) := f i

def with_blank (A : Type) : family :=
  ⟨option A,bool,A → bool,read_with_blank⟩

lemma all_bits (A : Type) (fin : listed A) : cube (λ (w : A → bool) (x : A),w x) :=
begin
  refine ⟨fin.funspace listed_bool,⟨λ _,ff⟩,_⟩, intros w i, 
  exact ⟨put w i (bnot (w i)),λ e,bool_other _ ((put_self _ _ _).symm.trans e),
    same_off.put _ _ _⟩
end

lemma bits_dim (s : size A n) : (bits A).dim n :=
begin
  refine ⟨⟨A,id,A → bool,id,s,all_bits A s.finite⟩,_⟩, 
  intros m h, cases h with D h, cases h with q h, cases h with R h, cases h with r h,
  exact h.1.le s q h.2.injective
end

lemma bits_fin (s : size A n) : (bits A).finite :=
  ⟨s.finite,listed_bool,s.finite.funspace listed_bool⟩

lemma blank_fin (s : size A n) : (with_blank A).finite :=
  ⟨s.finite.opt,listed_bool,s.finite.funspace listed_bool⟩

lemma has_blank (A : Type) : anchor (with_blank A) := ⟨none,λ x y,rfl⟩

end ds
namespace ds
variables {A B D : Type} {a b k n m : ℕ} {F G : family}

lemma blank_bound (s : size A n) (q : D → (with_blank A).X)
  (d : size {i : D // useful (with_blank A) q i} k) : k ≤ n :=
begin
  have ne : ∀ i : {j : D // useful (with_blank A) q j}, q i.val ≠ none,
  { intros i eq, cases i.property.2 with x h, cases h with y h, apply h, rw eq, refl },
  apply d.le (s.opt.without none) (λ i,⟨q i.val,ne i⟩),
  intros i j h, have e := congr_arg subtype.val h, exact subtype.eq (j.property.1 _ e)
end

lemma blank_dim (s : size A n) : (with_blank A).dim n :=
begin
  refine ⟨⟨A,some,A → bool,id,s,all_bits A s.finite⟩,_⟩,
  intros m h, cases h with D h, cases h with q h, cases h with R h, cases h with r h,
  have ne : ∀ i, q i ≠ none,
  { intros i eq, cases h.2.2.2 (classical.choice h.2.2.1) i with y hy,
    apply hy.1, unfold family.trace, rw eq, refl },
  apply h.1.le (s.opt.without none) (λ i,⟨q i,ne i⟩),
  intros i j e, have same := congr_arg subtype.val e, exact h.2.injective same
end

lemma small_domains (x : size F.X (a+1)) (y : size G.X (b+1)) :
  (F.product G).at_most (low a b) :=
begin
  intros m h, cases h with D h, cases h with q h, cases h with R h, cases h with r h,
  cases le_or_gt m (max (a+1) (b+1)) with small big,
  { exact le_trans small (le_max_left _ _) },
  { have aa := nat.lt_of_le_of_lt (le_max_left (a+1) (b+1)) big,
    have bb := nat.lt_of_le_of_lt (le_max_right (a+1) (b+1)) big,
    apply le_trans _ (le_max_right _ _),
    exact count_product h.2 h.1 (λ k, repeated x h.1 aa _)
      (λ k,repeated y h.1 bb _) }
end

theorem lowest (a b : ℕ) : attain (a+1) (b+1) (low a b) :=
begin
  cases any_size (a+1) with A x, cases any_size (b+1) with B y,
  have f := bits_dim x, have g := bits_dim y,
  exact ⟨bits A,bits B,bits_fin x,bits_fin y,positive_family f.1,positive_family g.1,
     f,g,product_lower f.1 g.1,small_domains x y⟩
end

theorem below_sum (a b : ℕ) : attain (a+1) (b+1) (a+1+b) :=
begin
  cases any_size (a+1) with A x, cases any_size (b+1) with B y,
  have f := blank_dim x, have g := bits_dim y,
  refine ⟨with_blank A,bits B,blank_fin x,bits_fin y,positive_family f.1,positive_family g.1,
     f,g,combine (use_anchor (has_blank A) f.1) (pin g.1),_⟩,
  intros m h, cases h with D h, cases h with q h, cases h with R h, cases h with r h,
  cases le_or_gt m (b+1) with small big,
  { apply nat.le_trans small, rw nat.add_right_comm, exact nat.le_add_left _ _ },
  { exact count_product h.2 h.1 (λ k,blank_bound x _) (λ k,repeated y h.1 big _) }
end

end ds
