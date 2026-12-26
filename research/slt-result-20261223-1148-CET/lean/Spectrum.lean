/-
Complete set of attainable ordinary DS dimensions of two-factor products.
Positive marginal dimensions are written as a+1 and b+1 throughout.
-/
import .SmallProducts
noncomputable theory
namespace ds

def high (a b : ℕ) := (a+1)+(b+1)+min a b
def in_range (a b m : ℕ) := low a b ≤ m ∧ m ≤ high a b

theorem bounds {a b m : ℕ} {F G : family}
  (f : F.dim (a+1)) (g : G.dim (b+1)) (p : (F.product G).dim m) :
  in_range a b m := ⟨p.2 _ (product_lower f.1 g.1),product_upper f.2 g.2 _ p.1⟩

theorem interval {a b m : ℕ} (h : in_range a b m) : attain (a+1) (b+1) m :=
begin
  cases @nat.le_total ((a+1)+(b+1)) m with big small,
  { cases nat.le.dest big with k hk, subst m,
    have le : k ≤ min a b := nat.le_of_add_le_add_left h.2,
    exact (above_sum (le_trans le (min_le_left _ _)) (le_trans le (min_le_right _ _))).forget },
  { cases lt_or_eq_of_le small with less eq,
    { have up : m ≤ a+1+b := nat.le_of_lt_succ less,
      cases lt_or_eq_of_le up with u eq,
      { rw nat.add_right_comm at u,
        have min : m ≤ low a b := le_trans (nat.le_of_lt_succ u) (le_max_right _ _),
        rw nat.le_antisymm min h.1, exact lowest _ _ },
      { rw eq, exact below_sum _ _ } },
    { rw eq, exact (above_sum (nat.zero_le a) (nat.zero_le b)).forget } }
end

/-- All examples can be taken finite and the bounds hold without
    finiteness of the underlying families or label sets. -/
theorem spectrum (a b m : ℕ) :
  (∀ F G : family, F.dim (a+1) → G.dim (b+1) → (F.product G).dim m → in_range a b m) ∧
  (in_range a b m → attain (a+1) (b+1) m) :=
  ⟨λ F G h g p,bounds h g p,interval⟩

theorem main :
  (∀ a b m : ℕ,
    (∀ F G : family, F.dim (a+1) → G.dim (b+1) → (F.product G).dim m → in_range a b m) ∧
    (in_range a b m → attain (a+1) (b+1) m)) ∧
  (∀ a b : ℕ,
    (∀ F G : family, F.at_most (a+1) → G.at_most (b+1) → (F.product G).at_most (high a b)) ∧
    attain (a+1) (b+1) (high a b)) ∧
  (∀ k : ℕ, ∃ F : family, F.finite ∧ F.inhabited ∧ anchor F ∧ size F.X (k*3+2) ∧
    F.dim (k+1) ∧ (F.product F).dim (k*3+2)) ∧
  (∀ F G : family, F.at_most 3 → G.at_most 3 → (F.product G).at_most 8) ∧
  (∃ F : family, F.finite ∧ F.inhabited ∧ size F.X 8 ∧ F.dim 3 ∧ (F.product F).dim 8) :=
  ⟨spectrum,maximum,sharp_square,sharp_eight⟩

end ds
