/-
Existence of finite systems at every width, with full color alternatives.
-/
import .Finite
import .AddGraph
noncomputable theory
namespace ds

theorem systems (k : ℕ) :
  ∃ (I : Type) (H : system I), size I k ∧ H.R ∧ H.P ∧ H.all_colors :=
begin
  induction k with k ih,
  { have p := system.zero_good,
    exact ⟨empty,system.zero,size_empty,p.1,p.2.1,system.zero.all_of_C p.2.2 [] 
      (λ i, empty.rec _ i) (nat.le_refl _)⟩ },
  { cases ih with I ih, cases ih with H ih, cases ih with hi hs,
    cases H.add.grow (H.add_good hs.1 hs.2.1 hs.2.2) (k+1) with K hk,
    refine ⟨option I,K,hi.opt,hk.1,hk.2.1,_⟩,
    cases hi.opt with l hl, exact K.all_of_C hk.2.2 l hl.2.1 (le_of_eq hl.2.2) }
end

end ds
