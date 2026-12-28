/-
Q2, pointwise charge to an ordered sample for either chosen sign.
-/
import .SparseCounts
import .SparseWeights

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace sparse

variables {J E I : Type} [fintype J] [fintype E] [fintype I]

def side (s : bool) (P : Prop) : Prop := if s then P else ¬ P
def fee (s : bool) (P : Prop) (u : ℝ) (k : ℕ) : ℝ := if side s P then u else k
lemma fee_nn (s : bool) (P : Prop) {u : ℝ} (k : ℕ) (h : 0 ≤ u) : 0 ≤ fee s P u k :=
by unfold fee; split_ifs; [exact h,exact nat.cast_nonneg _]

lemma at_pair {x y w R l : ℝ} {P Q : Prop} (nest : P → Q)
  (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : w ≤ 1) (hR : x+y ≤ R) (hl : 0 ≤ l)
  (hs : l*R ≤ 1) (i j : ℕ) (s : bool) :
  l * ((i : ℝ)*(if s then x+w*y else x) + (j : ℝ)*(if s then y else y+w*x)
              - R*(((i:ℝ)+j)^2-((i:ℝ)+j))) ≤
  fee s P (l*x) i + fee s Q (l*y) j :=
begin
  have lx := mul_nonneg hl hx, have ly := mul_nonneg hl hy,
  have sx : l*(w*x) ≤ l*x := mul_le_mul_of_nonneg_left
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw hx) hl,
  have sy : l*(w*y) ≤ l*y := mul_le_mul_of_nonneg_left
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw hy) hl,
  have size := mul_le_mul_of_nonneg_left hR hl,
  have hpos := add_nonneg (fee_nn s P i lx) (fee_nn s Q j ly),
  by_cases h : i+j ≤ 1,
  { have h' : (i=0 ∧ j=0) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=1) := by omega,
    rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩,
    { simpa using hpos },
    all_goals {
      cases s; by_cases hp : P; by_cases hq : Q;
      try { exact (hq (nest hp)).elim };
      simp [fee,side,hp,hq]; linarith only [lx,ly,sx,sy,hs,size] } },
  { have hi : 0 ≤ (i:ℝ) := nat.cast_nonneg i,
    have hj : 0 ≤ (j:ℝ) := nat.cast_nonneg j,
    have h2 : (2:ℝ) ≤ (i:ℝ)+j,
    { have t : 2 ≤ i+j := by omega,
      exact_mod_cast t },
    have hR' := (add_nonneg hx hy).trans hR,
    have h3 := mul_nonneg hR' (mul_nonneg (add_nonneg hi hj) (sub_nonneg.mpr h2)),
    have ha : (if s then x+w*y else x) ≤ R,
    { split_ifs; linarith [mul_le_mul_of_nonneg_right hw hy] },
    have hb : (if s then y else y+w*x) ≤ R,
    { split_ifs; linarith [mul_le_mul_of_nonneg_right hw hx] },
    refine le_trans (mul_nonpos_of_nonneg_of_nonpos hl _) hpos,
    linarith only [mul_le_mul_of_nonneg_left ha hi,mul_le_mul_of_nonneg_left hb hj,h3] }
end
/-- The selected sign and success set may depend on the whole sample.
A positive sign pays mean successes and sample errors.
A negative sign pays mean errors and sample successes. -/
def cost (q : row J E → ℝ) (P : row J E → Prop) (s : bool) (z : I → row J E) :=
  ∑ x, fee s (P x) (len I*q x) (count x z)

def nested (P : row J E → Prop) := ∀ j, P (a j) → P (b j)

variables {q : row J E → ℝ} {w : J → ℝ} {R l : ℝ}

lemma pointwise (hq : law q) (hl : 0 ≤ l) (hlen : l*len J = len I)
  (hs : l*R ≤ 1) (hR : ∀ j, size q j ≤ R) (hw : ∀ j, w j ≤ 1)
  (z : I → row J E) {P : row J E → Prop} (nest : nested P) (s : bool) :
  l*(total (value q w s) z - R*repeats z) ≤ cost q P s z :=
begin
  unfold cost, rw [sum_row],
  refine le_trans _ (le_add_of_nonneg_right _),
  swap, { apply sum_nonneg, intros x _, exact fee_nn _ _ _ (mul_nonneg (nat.cast_nonneg _) (hq.1 _)) },
  unfold value repeats,
  rw [total_rows,mul_sum,← sum_sub_distrib,mul_sum],
  apply sum_le_sum, intros j _,
  rw [both_count],
  have hw' := at_pair (nest j) (A_nn hq j) (B_nn hq j) (hw j) (hR j) hl hs
                     (count (a j) z) (count (b j) z) s,
  have fa : l*A q j = len I*q (a j) := by unfold A; rw [← mul_assoc,hlen],
  have fb : l*B q j = len I*q (b j) := by unfold B; rw [← mul_assoc,hlen],
  rw [fa,fb] at hw',
  exact hw'
end

end sparse
end ds_audit
