/-
A finite expansion of an expectation as a whole product law changes.
Only bounded changes on single replacements are needed. No calculus.
-/
import .TransferStep

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

open function
variables {I Z : Type} [fintype Z] [fintype I] {p r : Z → ℝ} {x : Z} {h : ℝ}

def stable (F : (I → Z) → ℝ) (L : ℝ) :=
  ∀ (i : I) (z : I → Z) (a b : Z), F (update z i a) - F (update z i b) ≤ L

lemma step_bound (hr : law r) (x : Z) {F : (I → Z) → ℝ} {L : ℝ}
    (c : stable F L) (i : I) (z : I → Z) :
    -L ≤ effect r x F i z ∧ effect r x F i z ≤ L :=
begin
  unfold effect, rw [←avg_const hr (F (update z i x)),←avg_sub],
  exact ⟨(avg_const hr (-L)).symm.trans_le
      (avg_le hr (λ a,by linarith only [c i z x a])),
    (avg_le hr (λ a,c i z a x)).trans_eq (avg_const hr L)⟩
end

lemma start (p s : Z → ℝ) :
   product (mix p s (∅ : finset I)) = samples p :=
by funext z;simp [product,mix,samples]

lemma finish (p s : Z → ℝ) :
   product (mix p s (univ : finset I)) = samples s :=
by funext z;simp [product,mix,samples]

lemma change_lower (hp : law p) (hr : law r) (lo : 0 ≤ h) (hi : h ≤ p x)
    {F : (I → Z) → ℝ} {L : ℝ} (c : stable F L) (J : finset I) :
    avg (samples p) F - (J.card:ℝ)*h*L ≤
      avg (product (mix p (move p r x h) J)) F :=
begin
  induction J using finset.induction_on with i J ne ih,
  { rw [start],simp },
  rw [card_insert_of_not_mem ne,nat.cast_add,nat.cast_one,insert_move hp _ _ _ _ ne],
  have lawP := product_law (mix_law hp (move_law hp hr lo hi) J),
  have b := (avg_const lawP (-L)).symm.trans_le
       (avg_le lawP (λ z,(step_bound hr x c i z).1)),
  linarith only [ih,mul_le_mul_of_nonneg_left b lo]
end

lemma quadratic (hp : law p) (hr : law r) (lo : 0 ≤ h) (hi : h ≤ p x)
    {F : (I → Z) → ℝ} (c : stable F 1) (J : finset I) :
    avg (samples p) F + h*(∑ i in J,avg (samples p) (effect r x F i)) -
      (J.card:ℝ)*(J.card-1:ℝ)*h^2 ≤
      avg (product (mix p (move p r x h) J)) F :=
begin
  induction J using finset.induction_on with i J ne ih,
  { rw [start],simp },
  rw [card_insert_of_not_mem ne,nat.cast_add,nat.cast_one,insert_move hp _ _ _ _ ne,
    sum_insert ne],
  have u : stable (effect r x F i) 2,
  { intros j z a b,linarith only [(step_bound hr x c i (update z j a)).2,
    (step_bound hr x c i (update z j b)).1] },
  have g := change_lower hp hr lo hi u J,
  linarith only [ih,mul_le_mul_of_nonneg_left g lo]
end

end transfer
end ds_audit
