/-
An exact sum of maximum likelihoods over ternary words.
Binary integers let the kernel evaluate the short recurrence by reduction.
-/
import .VoteCons
import data.num.lemmas

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
local attribute [-instance] fin.decidable_eq decidable_eq_of_subsingleton

abbreviation tri := option bool

def heavy (a : ℝ) (i j : tri) := if j=i then a else 1

def ceiling3 (u v w : ℝ) := max u (max v w)

def pot {I : Type} [fintype I] (a r s t : ℝ) (x : I → tri) :=
   ceiling3 (r*samples (heavy a none) x)
     (s*samples (heavy a (some tt)) x) (t*samples (heavy a (some ff)) x)

def bill (a : ℝ) (n : ℕ) (r s t : ℝ) := ∑ x : fin n → tri, pot a r s t x

lemma tri_sum (f : tri → ℝ) :
   (∑ i,f i) = f none + (f (some tt)+f (some ff)) :=
by rw [fintype.sum_option,fintype.sum_bool]

lemma bill_zero (a r s t : ℝ) : bill a 0 r s t=ceiling3 r s t :=
begin
  have E : ∀ x : fin 0 → tri,pot a r s t x=ceiling3 r s t,
  { intro x, simp [pot,samples] },
  unfold bill, simp_rw [E], simp [fintype.card_fun]
end

lemma bill_step (a : ℝ) (n : ℕ) (r s t : ℝ) :
    bill a (n+1) r s t =
      bill a n (r*a) s t + (bill a n r (s*a) t + bill a n r s (t*a)) :=
begin
  unfold bill, rw [split_word,tri_sum],
  simp only [pot,push_samples],
  simp [heavy,mul_assoc]
end

def larger (r s : pos_num) := if r ≤ s then s else r

def tree (a : pos_num) (n : ℕ) : pos_num → pos_num → pos_num → pos_num :=
 nat.rec_on n (λ r s t,larger r (larger s t))
   (λ k f r s t,f (r*a) s t + (f r (s*a) t + f r s (t*a)))

lemma real_add (r s : pos_num) : ((r+s : pos_num) : ℝ) = r+s :=
by rw [←pos_num.cast_to_nat,pos_num.add_to_nat,nat.cast_add,pos_num.cast_to_nat,
  pos_num.cast_to_nat]

lemma real_mul (r s : pos_num) : ((r*s : pos_num) : ℝ) = r*s :=
by rw [←pos_num.cast_to_nat,pos_num.mul_to_nat,nat.cast_mul,pos_num.cast_to_nat,
  pos_num.cast_to_nat]

lemma real_larger (r s : pos_num) : (larger r s : ℝ) = max (r:ℝ) s :=
begin
  have E : (r:ℝ) ≤ s ↔ r≤s,
  { rw [←pos_num.cast_to_nat,←pos_num.cast_to_nat s,nat.cast_le], exact pos_num.le_to_nat },
  unfold larger, split_ifs with h,
  { exact (max_eq_right (E.mpr h)).symm },
  { exact (max_eq_left (le_of_not_ge (mt E.mp h))).symm }
end

theorem bill_tree (a : pos_num) (n : ℕ) (r s t : pos_num) :
   bill a n r s t = (tree a n r s t : ℝ) :=
begin
  induction n with n ih generalizing r s t,
  { change bill a 0 r s t = (larger r (larger s t) : ℝ),
    rw [real_larger,real_larger,bill_zero], refl },
  { change bill a (n+1) r s t = ((tree a n (r*a) s t +
       (tree a n r (s*a) t + tree a n r s (t*a)) : pos_num) : ℝ),
    rw [bill_step,real_add,real_add,←ih,←ih,←ih,real_mul,real_mul,real_mul] }
end

end mode

end agnostic
end ds_audit
