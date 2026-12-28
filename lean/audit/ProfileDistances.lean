/-
Use d = 1/(4q), with d = 0 for infinitely many labels. A change of
alphabet for the second class is harmless for these universal lower bounds.
-/
import .ProfileTail

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve
open symbol

variables {H K X Y U V : Type} {T : H → X → Y} {S : K → U → V} {d r : ℝ}

def gap (Y : Type) (d : ℝ) :=
  (∃ f : fintype Y,d = 1/(4*(@symbol.n Y f))) ∨ (infinite Y ∧ d=0)

def enhanced (d : ℝ) := 1/12+4*d^2

lemma gap_nonneg (h : gap Y d) : 0 ≤ d :=
begin
  rcases h with ⟨f,rfl⟩|⟨_,rfl⟩,
  { unfold symbol.n,exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (nat.cast_nonneg _)) },
  { exact le_rfl }
end

lemma improved (d : ℝ) : d < enhanced d :=
begin
  rw [←sub_pos],
  rw [show enhanced d-d=4*(d-1/8)^2+1/48,by unfold enhanced;ring],
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)
end

lemma tensor_gap (h : gap Y d) : gap (Y × Y) (4*d^2) :=
begin
  rcases h with ⟨f,rfl⟩|⟨i,rfl⟩,
  { letI := f, left,refine ⟨by apply_instance,_⟩,unfold symbol.n,
    rw [fintype.card_prod,nat.cast_mul,div_pow,one_pow,mul_pow,pow_two (fintype.card Y : ℝ)],
    by_cases h : (fintype.card Y : ℝ)=0,
    { simp [h] },
    { field_simp [h], ring } },
  { letI := i, exact or.inr ⟨by apply_instance,by norm_num⟩ }
end

variables [nonempty H] [nonempty K]

lemma first_price (ns : ∃ x,changes T x) (all : ∀ x,identifying T x) (h : gap Y d) :
    achieved T (1/4-d) :=
begin
  have E := (single_values T ns).2.2.2,
  rcases h with ⟨f,rfl⟩|⟨i,rfl⟩,
  { letI := f,
    haveI : nonempty Y := by obtain ⟨x,a,b,h⟩ := ns; exact ⟨T a x⟩,
    have p := npos Y,
    rw [show 1/4-1/(4*symbol.n Y)=alpha (symbol.n Y),
      by unfold alpha; field_simp [p.ne']; ring],
    exact E.1 all f },
  { rw [sub_zero], exact E.2.1 all i }
end

lemma lower_marginal (h : gap Y d) (op : opposite T S) (pair : close_at T S 1 r) :
    d ≤ r :=
begin
  obtain ⟨u,v,hu,hv,near⟩ := pair,
  have e : u = 1/4-d := symbol.unique hu (first_price op.1 op.2.1 h).1,
  have b := (single_values S (shared_changes op.2.2)).2.1 op.2.2 _ hv,
  exact (show d ≤ v-u,by linarith only [e,b]).trans ((le_abs_self _).trans near)
end

lemma lower_square (h : gap Y d) (op : opposite T S)
    (pair : close_at (tensor T) (tensor S) 1 r) : enhanced d ≤ r :=
begin
  obtain ⟨u,v,hu,hv,near⟩ := pair,
  have E := first_price (change_pair op.1) (identifies_product op.2.1) (tensor_gap h),
  have e : u = 1/4-4*d^2 := symbol.unique hu E.1,
  have b := (square_values S (shared_changes op.2.2)).2.1 op.2.2 _ hv,
  exact (show enhanced d ≤ v-u,by unfold enhanced;linarith only [e,b]).trans
    ((le_abs_self _).trans near)
end

end curve
end agnostic
end ds_audit
