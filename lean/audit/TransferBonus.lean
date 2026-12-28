/-
The selected direction uses the winning sign after putting the removed
row back. A competing column can only help on the new lottery.
-/
import .TransferSign

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

open function
variables {I Z H : Type} [fintype Z] [fintype I] [fintype H] [nonempty H]
variables {T : H → Z → ℝ} {p r : Z → ℝ} {x : Z} {h b a : ℝ} {z : I → Z} {s : bool}

def after (T : H → Z → ℝ) (p : Z → ℝ) (i : I) (z : I → Z) (s : bool) (u : Z) :=
  peak (λ j,sign s*(partial_score T p i z j+T j u))

def bonus (T : H → Z → ℝ) (p r : Z → ℝ) (a : ℝ) (i : I) (z : I → Z) (s : bool) :=
    avg r (after T p i z s) - (top T p i z s + sign s * a)

lemma dominates_after (T : H → Z → ℝ) (p : Z → ℝ) (i : I) (z : I → Z) (s : bool) (u : Z) :
    after T p i z s u ≤ score T p (update z i u) :=
begin
  refine peak_le _,intros j,rw [←entry],exact dominates _ _ _ _ _
end

lemma common_after {i : I} (u : balanced T r x b a) (w : wins T p (update z i x) s) :
    score T p (update z i x) ≤ top T p i z s + sign s * b :=
begin
  obtain ⟨j,g⟩ := w,rw [g,entry,(u j).1,mul_add],
  exact add_le_add_right (le_peak (λ l,sign s * partial_score T p i z l) j) _
end

lemma opportunity {i : I} (hr : law r) (u : balanced T r x b a) {j : H}
    (m : top T p i z s = sign s * partial_score T p i z j)
    {f : Z → ℝ} (g : ∀ v, top T p i z s + sign s * T j v + f v ≤ after T p i z s v) :
    avg r f ≤ bonus T p r a i z s :=
begin
  have E := avg_le hr g,
  rw [avg_add,avg_add,avg_const hr,avg_scale,(u j).2] at E,
  unfold bonus,linarith only [E]
end

lemma cash (T : H → Z → ℝ) (p : Z → ℝ) (i : I) (z : I → Z) (s : bool) (u : Z) (j : H) :
    sign s*partial_score T p i z j + sign s*T j u ≤ after T p i z s u :=
by rw [←mul_add];exact le_peak (λ l,sign s*(partial_score T p i z l+T l u)) j

lemma nonnegative (hr : law r) (u : balanced T r x b a) (p : Z → ℝ) (i : I)
    (z : I → Z) (s : bool) : 0 ≤ bonus T p r a i z s :=
begin
  obtain ⟨j,h⟩ := at_peak (λ l,sign s * partial_score T p i z l),
  have m : top T p i z s = sign s * partial_score T p i z j := h,
  refine (avg_const hr 0).symm.trans_le (opportunity hr u m _),
  intro v, rw [m,add_zero],exact cash _ _ _ _ _ _ _
end

lemma rival {i : I} (hr : law r) (u : balanced T r x b a) {j : H}
    (m : top T p i z s = sign s * partial_score T p i z j)
    (k : H) (v : Z) :
    r v * max 0 (sign s*(T k v-T j v)-(top T p i z s-sign s*partial_score T p i z k))
      ≤ bonus T p r a i z s :=
begin
  let d := sign s*(T k v-T j v)-(top T p i z s-sign s*partial_score T p i z k),
  have h : avg r (λ t,if t=v then max 0 d else 0) = r v * max 0 d :=
    by simp [avg,mul_ite],
  rw [←h],refine opportunity hr u m _,intro t,
  have g : top T p i z s+sign s*T j t ≤ after T p i z s t := by rw [m]; exact cash _ _ _ _ _ _ _,
  by_cases e : t=v,
  { subst t,rw [if_pos rfl],rcases le_total d 0 with q|q,
    { rw [max_eq_left q,add_zero],exact g },
    rw [max_eq_right q],
    dsimp only [d],linarith only [cash T p i z s v k] },
  { rw [if_neg e,add_zero],exact g }
end

end transfer
end ds_audit
