/-
Three changes in a two-coordinate slice force a triangle.  The two
coordinates have unrelated label types and unrelated edge namings.
No bound on their sizes is required.
-/
namespace ds
namespace spare
variables {A B N : Type}

def simple (meets : A → N → Prop) : Prop :=
  ∀ {x y i j}, x ≠ y → meets x i → meets y i →
    meets x j → meets y j → i = j

def moves (R : A → B → Prop) : Prop :=
  ∀ {x y}, R x y →
  (∃ x', x ≠ x' ∧ R x' y) ∧ (∃ y', y ≠ y' ∧ R x y')

def covers (R : A → B → Prop) (L : A → N → Prop) (M : B → N → Prop) (i : N) :=
  ∀ {x y}, R x y → L x i ∨ M y i

end spare
open spare

/-- At the initial row, i is sole on the left, k sole on the right, and
j shared. Other coordinates are frozen and meet none of these names. -/
theorem spare_triangle {A B N : Type} {L : A → N → Prop} {M : B → N → Prop}
    {R : A → B → Prop} (sl : simple L) (sr : simple M) (move : moves R)
    {i j k : N} (ci : covers R L M i) (cj : covers R L M j) (ck : covers R L M k)
    {x : A} {y : B} (init : R x y)
    (li : L x i) (ri : ¬ M y i) (lj : L x j) (rj : M y j)
    (lk : ¬ L x k) (rk : M y k) :
    ∃ w p : A, x ≠ w ∧ w ≠ p ∧ x ≠ p ∧
      (L x i ∧ L w i) ∧ (L w k ∧ L p k) ∧ (L p j ∧ L x j) :=
begin
  have ij : i ≠ j := λ h,ri (h.symm ▸ rj),
  have jk : j ≠ k := λ h,lk (h ▸ lj),
  have ki : k ≠ i := λ h,lk (h.symm ▸ li),
  cases (move init).1 with w first, cases first with xw a,
  have wi := (ci a).resolve_right ri,
  have wj : ¬ L w j := λ h,ij (sl xw li wi lj h),
  cases (move a).2 with z second, cases second with yz b,
  have zj := (cj b).resolve_left wj,
  have zk : ¬ M z k := λ h,jk (sr yz rj zj rk h),
  have wk := (ck b).resolve_right zk,
  cases (move b).1 with p third, cases third with wp c,
  have pk := (ck c).resolve_right zk,
  have pi : ¬ L p i := λ h,ki (sl wp wk pk wi h),
  have xp : x ≠ p := λ h,pi (h ▸ li),
  have zi := (ci c).resolve_left pi,
  cases (move c).2 with t fourth, cases fourth with zt d,
  have ti := (ci d).resolve_left pi,
  have tj : ¬ M t j := λ h,ij (sr zt zi ti zj h),
  have pj := (cj d).resolve_right tj,
  exact ⟨w,p,xw,wp,xp,⟨li,wi⟩,⟨wk,pk⟩,⟨pj,lj⟩⟩
end

end ds
