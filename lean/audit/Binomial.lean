/-
The coefficient from counting W of size t+u and a choice of u deletions
inside J. Its exact formula is useful even for small n.
-/
import data.nat.choose.basic
import algebra.big_operators.ring
import algebra.big_operators.order
import tactic.ring

open finset
open_locale big_operators
namespace ds_audit
namespace graph

lemma distribution (f : ℕ → ℕ) (a : ℕ) :
  (∑ i in range (a.succ+1), f i * a.succ.choose i) =
    (∑ i in range (a+1), f (i+1) * a.choose i) + ∑ i in range (a+1), f i * a.choose i :=
begin
  have cap : (∑ i in range (a+1), f i * a.choose i) =
    (∑ i in range (a+1), f (i+1) * a.choose (i+1)) + f 0,
  { have h := sum_range_succ' (λ i, f i * a.choose i) (a+1),
    rw [sum_range_succ] at h,
    simpa only [nat.succ_eq_add_one, nat.choose_zero_right, nat.choose_eq_zero_of_lt
      (nat.lt_succ_self a),mul_zero,add_zero,mul_one] using h },
  rw [sum_range_succ',cap,←add_assoc,←sum_add_distrib,nat.choose_zero_right,mul_one],
  congr' 1,
  refine sum_congr rfl _,
  intros i hi,
  rw [nat.choose_succ_succ, mul_add]
end

lemma count_masks (N a t : ℕ) :
  (∑ u in range (a+1), N.choose (t+u)*a.choose u) = (N+a).choose (t+a) :=
begin
  induction a with a ih generalizing t,
  { simp },
  { rw [distribution (λ u, N.choose (t+u))],
    have h : ∀ i, N.choose (t+(i+1)) = N.choose (t+1+i) :=
      λ i, by rw [add_comm i 1,add_assoc],
    simp_rw [h], rw [ih,ih,add_comm, nat.add_succ N a, nat.add_succ t a, nat.choose_succ_succ],
    rw [add_assoc t 1, add_comm 1 a, ← add_assoc] }
end

/-- Aggregate bounds at every possible excess size u. The coefficient K
    is shared by all levels. No factor for the number of sizes is needed. -/
lemma sum_masks {N a t K : ℕ} (f : ℕ → ℕ)
  (hf : ∀ u ≤ a, f u ≤ N.choose (t+u)*a.choose u*K) :
  (∑ u in range (a+1), f u) ≤ (N+a).choose (t+a)*K :=
begin
  rw [←count_masks, sum_mul],
  exact sum_le_sum (λ u hu, hf u (nat.le_of_lt_succ (mem_range.mp hu)))
end

end graph
end ds_audit
