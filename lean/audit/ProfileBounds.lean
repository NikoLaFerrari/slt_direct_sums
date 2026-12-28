/-
A one-coordinate lower bound works even if the second model has a
larger alphabet. Exact agreement at the first two samples changes the radius.
-/
import .ProfileBinary

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve
open symbol

variables {Y H K X U V : Type} {T : H → X → Y} {S : K → U → V} {ε u v d : ℝ} {n : ℕ}

lemma common_cost (a : value T n u) (b : value S n v) :
   common T S n ε ↔ |v-u| ≤ 2*ε :=
begin
  rw [midpoint],
  refine ⟨_,λ h,⟨u,v,a,b,h⟩⟩,rintro ⟨x,y,h,g,r⟩,
  rwa [symbol.unique a h,symbol.unique b g]
end

variables [nonempty H] [nonempty K]

lemma exact_price (inj : function.injective T) (inj' : function.injective S)
    (op : opposite T S) (same : same_value T S 1 ∧ same_value T S 2) :
    achieved T (1/4) ∧ achieved S (1/4) ∧
      achieved (tensor T) (1/4) ∧ achieved (tensor S) (1/2) ∧
      ∀ ε : ℝ,common (tensor T) (tensor S) 1 ε ↔ 1/8 ≤ ε :=
begin
  obtain ⟨a,b,c,g⟩ := split_first inj inj' op.1 op.2.1 op.2.2 same,
  refine ⟨a,b,c,g,_⟩,intro r,
  rw [common_cost c.1 g.1,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2-1/4)],
  split;intro h;linarith
end

lemma budget_lower [fintype Y] (op : opposite T S) (q : ℕ) (h : fintype.card Y ≤ q) :
    (close_at T S 1 d → 1/(4*(q:ℝ)) ≤ d) ∧
    (close_at (tensor T) (tensor S) 1 d → 1/12+1/(4*(q:ℝ)^2) ≤ d) :=
begin
  have E := at_budget Y q h (label_room op.1),
  have F : gap Y (1/(4*symbol.n Y)) := or.inl ⟨by apply_instance,rfl⟩,
  refine ⟨λ g,E.trans (lower_marginal F op g),_⟩,
  intro g,
  have G := enhanced_le (by exact div_nonneg zero_le_one
    (mul_nonneg (by norm_num) (nat.cast_nonneg _))) E,
  have pos : 0 < (q:ℝ),
  { haveI : nonempty Y := by obtain ⟨x,a,b,h⟩ := op.1;exact ⟨T a x⟩,
    exact_mod_cast (fintype.card_pos.trans_le h) },
  rw [show 1/12+1/(4*(q:ℝ)^2)=enhanced (1/(4*(q:ℝ))),
    by unfold enhanced;field_simp [pos.ne'];ring],
  exact G.trans (lower_square F op g)
end

lemma arbitrary_labels (op : opposite T S)
    (a : close_at (tensor T) (tensor S) 1 d) : 1/12 ≤ d :=
begin
  cases fintype_or_infinite Y with f i,
  { letI := f,
    have b := (budget_lower op _ le_rfl).2 a,
    exact le_trans (le_add_of_nonneg_right
      (div_nonneg zero_le_one (mul_nonneg (by norm_num) (sq_nonneg _)))) b },
  { have b := lower_square (show gap Y 0,from or.inr ⟨i,rfl⟩) op a,
    norm_num [enhanced] at b,exact b }
end

end curve
end agnostic
end ds_audit
