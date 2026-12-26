/-
Combining the independent construction and universal upper bound.
-/
import .Square
import .Upper
noncomputable theory
namespace ds

theorem square_bound {F : family} {k : ℕ} (d : F.at_most (k+1)) :
  (F.product F).at_most (k*3+2) :=
begin
  have h := product_upper d d,
  have eq : k*3+2 = (k+1)+(k+1)+min k k,
  { rw [min_eq_left (nat.le_refl k),nat.mul_succ,nat.mul_succ,nat.mul_one],
    change (k+k+k).succ.succ = k.succ+k.succ+k,
    rw [nat.add_succ,nat.succ_add,nat.succ_add,nat.succ_add] },
  rw eq, exact h
end

theorem sharp_square (k : ℕ) :
  ∃ F : family, F.finite ∧ F.inhabited ∧ anchor F ∧ size F.X (k*3+2) ∧
    F.dim (k+1) ∧ (F.product F).dim (k*3+2) :=
begin
  cases square_witness k with F h, cases h with fin h, cases h with occ h,
  cases h with anc h, cases h with card h,
  exact ⟨F,fin,occ,anc,card,h.1,h.2,square_bound h.1.2⟩
end

theorem sharp_eight :
  (∀ F G : family, F.at_most 3 → G.at_most 3 → (F.product G).at_most 8) ∧
  (∃ F : family, F.finite ∧ F.inhabited ∧ size F.X 8 ∧ F.dim 3 ∧ (F.product F).dim 8) :=
begin
  refine ⟨λ F G d e,@product_upper 2 2 F G d e,_⟩,
  cases sharp_square 2 with F h, exact ⟨F,h.1,h.2.1,h.2.2.2⟩
end

end ds
