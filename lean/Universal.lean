/-
One fixed countable class per dimension. The same choices maximize
all finite products at once, including unequal marginal dimensions.
-/
import .Matrices
noncomputable theory
namespace ds
variables {J : Type} {s : J} {l : list J} {k : J → ℕ}
variables {F G : family} {a b m : ℕ}

lemma universal_partner (h : F.at_most (a+1)) (G : family) :
  simulates ((universal (a+1)).product G) (F.product G) :=
  (universal_all h).product (simulates.self G)

lemma universal_pair (a b : ℕ) :
  ((universal (a+1)).product (universal (b+1))).dim (high a b) :=
begin
  cases (maximum a b).2 with F p, cases p with G p,
  have g : simulates ((universal (a+1)).product (universal (b+1))) (F.product G) :=
    (universal_all p.2.2.2.2.1.2).product (universal_all p.2.2.2.2.2.1.2),
  exact ⟨g.shatters p.2.2.2.2.2.2.1, product_upper (universal_bound a) (universal_bound b)⟩
end

lemma universal_many (h : covers s l) (d : ∀ j,k j ≤ k s) :
  (tensor (λ j,universal (k j+1))).dim (many_max k s l) :=
begin
  cases many_sharp h d with A g,
  have sub : ∀ j,simulates (universal (k j+1)) (A j) :=
    λ j,universal_all (g.1 j).2.2.2,
  exact ⟨(simulates.tensor sub).shatters g.2.2.2.1,
    many_upper h (λ j,universal_bound (k j))⟩
end

lemma universal_power (h : covers s l) (n : ℕ) :
  (tensor (λ _ : J,universal (n+1))).dim (l.length*(n*2+1)+(n+1)) :=
begin
  have g := @universal_many J s l (λ _,n) h (λ _,nat.le_refl n),
  unfold many_max at g, rw total_const at g, exact g
end

end ds

namespace ds
noncomputable theory
open function
variables {D R J K : Type} {s : J} {l : list J} {n m : ℕ}

lemma size.agree (h : size D n) (p : size D m) : n = m :=
  nat.le_antisymm (h.le p id (λ x y e,e)) (p.le h id (λ x y e,e))

lemma size.indexed (h : size D n) : ∃ f : fin n → D,surjective f :=
begin
  cases h with l h, rw ←h.2.2, exact ⟨read_index l,λ x,at_index (h.2.1 x)⟩
end

lemma nth_unique {l : list D} (h : simple l) : injective (read_index l) :=
begin
  induction l with a l ih,
  { intros x y, exact false.elim (nat.not_lt_zero x.val x.2) },
  rw simple at h,
  have away : ∀ i,a ≠ read_index l i,
  { intro i, intro e, apply h.1, rw e,
    clear ih h e, induction l with b l ih,
    { exact false.elim (nat.not_lt_zero i.val i.2) },
    cases i with v hv, cases v with v,
    { exact or.inl rfl },
    { exact or.inr (ih ⟨v,nat.lt_of_succ_lt_succ hv⟩) } },
  intros x y, cases x with u hu, cases y with v hv, cases u with u; cases v with v; intro e,
  { refl },
  { exact false.elim (away ⟨v,nat.lt_of_succ_lt_succ hv⟩ e) },
  { exact false.elim (away ⟨u,nat.lt_of_succ_lt_succ hu⟩ e.symm) },
  { have z := ih h.2 (show read_index l ⟨u,nat.lt_of_succ_lt_succ hu⟩ =
      read_index l ⟨v,nat.lt_of_succ_lt_succ hv⟩,from e),
    have t : u = v := congr_arg fin.val z, subst u }
end

lemma size.onto (h : size D n) (p : size R n) : ∃ f : D → R,surjective f :=
begin
  cases h with l hl, rw ←hl.2.2 at p,
  cases p.indexed with b hb, have g : surjective (read_index l) := λ x,at_index (hl.2.1 x),
  cases classical.axiom_of_choice g with v hv,
  refine ⟨λ x,b (v x),_⟩, intro y, cases hb y with i hi, refine ⟨read_index l i,_⟩,
  have eq := nth_unique hl.1 (hv (read_index l i)), exact (congr_arg b eq).trans hi
end

lemma power_reindex (F : family) (h : size J n) (p : size K n) :
  simulates (tensor (λ _ : J,F)) (tensor (λ _ : K,F)) :=
begin
  cases h.onto p with a ha,
  intros D R q r gd gr,
  refine ⟨λ i j,q i (a j),λ x j,r x (a j),_⟩,
  intros x y i, split,
  { intro e, funext j, have w := congr_fun e (a j), exact w },
  { intro e, funext k, cases ha k with j hj, subst k, have w := congr_fun e j, exact w }
end

end ds
