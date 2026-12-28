/-
The symbol bound with blanks, with the sample size and number of names as the
only side conditions. All probability weights and learners are arbitrary.
-/
import .WitnessWindows

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I Z Y : Type} [fintype I] [nonempty I] [fintype Z] [fintype Y]
variables {n : ℕ} [nonempty (fin n)] {L : ℝ}

lemma induced_at {g : Y → Z} (hg : function.injective g) (p : Y → ℝ) (a : Y) :
   induced p g (g a) = p a :=
begin
  refine eq.trans (avg_map _ (spike a) (λ i,_)) (point_weight p a),
  unfold spike, rw [hg.eq_iff]
end

lemma subalphabet (e : Y ↪ Z) (lim : cap_mode I Z L) :
   cap_mode I Y L :=
begin
  intros p hp a,
  have H := lim _ (induced_law hp e) (e a),
  unfold rule_cost at H ⊢,
  rw [induced_at e.injective,←translate p e (λ x : I → Z,induced p e (modal x))] at H,
  dsimp only at H,
  simp_rw [modal_rename e.injective,induced_at e.injective] at H, exact H
end

lemma threshold_met (hn : 3≤n) (hz : 3≤fintype.card Z)
    (lim : cap_mode (fin n) Z L) : threshold n ≤ (n:ℝ)*L :=
begin
  obtain ⟨f⟩ : nonempty (bool ↪ Z) := function.embedding.nonempty_of_card_le
    (by rw [fintype.card_bool]; omega),
  obtain ⟨g⟩ : nonempty (tri ↪ Z) := function.embedding.nonempty_of_card_le
    (by change fintype.card (option bool) ≤ _; rw [fintype.card_option,fintype.card_bool]; omega),
  exact sufficient hn (subalphabet f lim) (subalphabet g lim)
end

variables [nonempty Z]

lemma large_alphabet (hn : 3≤n) (hz : 3≤fintype.card Z)
    (lim : cap_mode (fin n) Z L) {t : ℝ} {w : Z → ℝ} (h : law (marked t w))
    (a b : Z) : regret n t (w b) w a ≤ L :=
begin
  have e : 1 < len Z := by unfold len; exact_mod_cast (show 1 < fintype.card Z,by omega),
  exact discard hn e h lim (threshold_met hn hz lim) a b
end

/-- All sample sizes from three on and all finite alphabets of size at least three. -/
theorem with_blanks (hn : 3≤n) (hz : 3≤fintype.card Z) :
   (∃ F : (fin n → Z) → Z,∀ p,law p → ∀ a,rule_cost p a F ≤ L) ↔
    (cap_mode (fin n) Z L ∧ ∀ (t : ℝ) (w : Z → ℝ),
      law (marked t w) → ∀ a b,regret n t (w b) w a ≤ L) :=
begin
  refine ⟨_,λ h,⟨modal,h.1⟩⟩,
  rintro ⟨F,hF⟩, have B := mode_minimax F hF,
  exact ⟨B,λ t w h a b, large_alphabet hn hz B h a b⟩
end

end mode

end agnostic
end ds_audit
