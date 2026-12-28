/-
The symbol bound persists if the learner is given more observations.
-/
import .WitnessPrior

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
local attribute [-instance] fin.decidable_eq decidable_eq_of_subsingleton

variables {Z : Type} [fintype Z] {n k : ℕ} [nonempty (fin n)] {L : ℝ}

lemma extend_word (lim : cap_mode (fin n) Z L) :
    cap_mode (fin (n+1)) Z L :=
begin
  let F : (fin (n+1) → Z) → Z := λ x,modal (λ i : fin n,x i.succ),
  apply mode_minimax F,
  intros p hp b,
  have g : ∀ a x,F (push a x)=modal x :=
    by intros a x; dsimp only [F]; simp_rw [push_succ],
  unfold rule_cost, rw [split_avg], simp_rw [g,avg_const hp], exact lim p hp b
end

lemma longer [nonempty (fin k)] (lim : cap_mode (fin n) Z L) (le : n≤k) :
    cap_mode (fin k) Z L :=
begin
  have E : ∀ j, ∃ h : nonempty (fin (n+j)),
          @cap_mode (fin (n+j)) Z _ h _ L,
  { intro j, induction j with j ih,
    { exact ⟨(by apply_instance : nonempty (fin n)),lim⟩ },
    { obtain ⟨h,hh⟩ := ih, letI := h, exact ⟨(by apply_instance : nonempty (fin ((n+j)+1))),extend_word hh⟩ } },
  obtain ⟨j,e⟩ := nat.exists_eq_add_of_le le,
  have G : ∃ h : nonempty (fin k), @cap_mode (fin k) Z _ h _ L := by rw [e]; exact E j,
  exact classical.some_spec G
end

end mode

end agnostic
end ds_audit
