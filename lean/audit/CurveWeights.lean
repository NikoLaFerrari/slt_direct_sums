/-
Normalize a finite list of weights, or gather a finite law into a list of
actual observations. Both procedures preserve every test function.
-/
import .CurveGame

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve

open sparse
variables {A I : Type} [fintype I] {p : I → ℝ} {q : A → ℝ}

def entry (s : list A) (i : fin s.length) : A := s.nth_le i.val i.is_lt

lemma expand_list (s : list A) (q f : A → ℝ) :
   wt s q f = ∑ i : fin s.length,q (entry s i)*f (entry s i) :=
begin
  have E : list.of_fn (entry s)=s := list.of_fn_nth_le s,
  unfold wt, conv_lhs { rw [←E,list.map_of_fn,list.sum_of_fn] }
end

lemma mass_list (s : list A) (q : A → ℝ) :
   mass s q = ∑ i : fin s.length,q (entry s i) :=
by unfold mass; rw [expand_list]; simp

lemma mass_empty (s : list A) (hq : ∀ a,0 ≤ q a) (e : mass s q=0) (f : A → ℝ) :
   wt s q f=0 :=
begin
  rw [mass_list] at e, rw [expand_list],
  refine sum_eq_zero _,
  intros i hi,
  have g : q (entry s i) ≤ 0 := (single_le_sum (λ j _,hq (entry s j)) hi).trans_eq e,
  rw [le_antisymm g (hq _),zero_mul]
end

lemma normalize (s : list A) (hq : ∀ a,0 ≤ q a) (h : 0 < mass s q) :
   ∃ p : fin s.length → ℝ,law p ∧
     ∀ f : A → ℝ,wt s q f = mass s q * avg p (λ i,f (entry s i)) :=
begin
  refine ⟨λ i,q (entry s i)/mass s q,⟨λ i, div_nonneg (hq _) h.le,_⟩,_⟩,
  { rw [←sum_div,←mass_list,div_self h.ne'] },
  { intro f, rw [expand_list], unfold avg, rw [mul_sum],
    refine sum_congr rfl _,
    intros i hi, rw [←mul_assoc,mul_div_cancel' _ h.ne'] }
end

lemma gather (hp : law p) (z : I → A) :
   ∃ (s : list A) (q : A → ℝ), (∀ a,0≤q a) ∧ mass s q=1 ∧
     ∀ f : A → ℝ, wt s q f=avg p (λ i,f (z i)) :=
begin
  let s := univ.image z,
  let q : A → ℝ := λ a,∑ i,p i*(if z i=a then 1 else 0),
  have h : ∀ a,0 ≤ q a,
  { intro a, exact sum_nonneg (λ i _,mul_nonneg (hp.1 i) (by split_ifs; norm_num)) },
  have E : ∀ f : A → ℝ, wt s.to_list q f = avg p (λ i,f (z i)),
  { intro f, unfold wt, rw [sum_to_list], dsimp only [q], simp_rw [sum_mul],
    rw [sum_comm],
    refine sum_congr rfl _,
    intros i hi,
    have hi' : z i ∈ s := mem_image_of_mem z hi,
    rw [sum_eq_single_of_mem (z i) hi'],
    { simp },
    { intros j hj ne, rw [if_neg (ne.symm),mul_zero,zero_mul] } },
  exact ⟨s.to_list,q,h,(E (λ _,1)).trans (avg_const hp 1),E⟩
end

lemma all_weights (p f : I → ℝ) :
   wt (univ.to_list) p f = avg p f := sum_to_list _ _

lemma all_mass (hp : law p) : mass univ.to_list p=1 :=
  (all_weights p (λ _,1)).trans (avg_const hp 1)

end curve

end agnostic
end ds_audit
