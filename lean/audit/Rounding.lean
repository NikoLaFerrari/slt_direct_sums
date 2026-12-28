/-
Finite form of the relative rounding lemma in Fixed Marginal.
A deterministic decoder accepts an integer in [0,M) as its only seed.
No ordering on the output alphabet is assumed.
-/
import data.real.basic
import data.fintype.big_operators
import data.fintype.pi
import algebra.big_operators.order
import algebra.big_operators.ring
import tactic.linarith
import tactic.ring
import tactic.positivity
import tactic.field_simp
import tactic.norm_num
import tactic.choose
import tactic.simp_rw
import data.finset.lattice

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit

def law {Y : Type} [fintype Y] (q : Y → ℝ) :=
  (∀ y, 0 ≤ q y) ∧ (∑ y, q y) = 1

variables {Y : Type} [fintype Y] {q : Y → ℝ}

lemma law.le_one (hq : law q) (y : Y) : q y ≤ 1 :=
begin
  have h : q y ≤ ∑ t, q t := single_le_sum (λ t _, hq.1 t) (mem_univ y),
  exact h.trans_eq hq.2
end

lemma law.witness (hq : law q) : ∃ y, 0 < q y :=
begin
  by_contra hn,
  have e : ∑ y, q y = 0,
  { apply sum_eq_zero,
    exact λ y _, le_antisymm (le_of_not_gt (λ h, hn ⟨y,h⟩)) (hq.1 y) },
  exact zero_ne_one (e.symm.trans hq.2)
end

/-- Count a seed once if that seed gives the specified label. -/
def hits {M : ℕ} (a : fin M → Y) (y : Y) : ℕ :=
  fintype.card {u // a u = y}

def guess {M : ℕ} (a : fin M → Y) (y : Y) : ℝ :=
  (hits a y : ℝ) / M

private lemma slots (d : Y → ℕ) {M : ℕ} (hb : ∑ y, d y ≤ M) (y₀ : Y) :
  ∃ a : fin M → Y, ∀ y, d y ≤ hits a y :=
begin
  let V := Σ y : Y, fin (d y),
  have c : fintype.card V ≤ fintype.card (fin M),
  { simpa [V, fintype.card_sigma] using hb },
  obtain ⟨j⟩ := function.embedding.nonempty_of_card_le c,
  let a := function.extend j (λ v : V, v.1) (λ _,y₀),
  have hj : ∀ v : V, a (j v) = v.1,
  { exact λ v, j.injective.extend_apply _ _ v },
  refine ⟨a, λ y, _⟩,
  let k : fin (d y) → {u // a u = y} := λ u, ⟨j ⟨y,u⟩,hj ⟨y,u⟩⟩,
  have hk : function.injective k,
  { intro u, intro v, intro he,
    have hh := congr_arg (λ x : {u // a u = y}, x.val) he,
    have hj' : j ⟨y,u⟩ = j ⟨y,v⟩ := hh,
    exact eq_of_heq (sigma.mk.inj_iff.mp (j.injective hj')).2 },
  simpa only [fintype.card_fin] using fintype.card_le_of_injective k hk
end

private def demand (x : ℝ) : ℕ := ⌈x⌉₊ - 1

private lemma bounds {x : ℝ} (hx : 0 ≤ x) :
  x - 1 ≤ (demand x : ℝ) ∧ (demand x : ℝ) ≤ x ∧ (0 < x → (demand x : ℝ) < x) :=
begin
  unfold demand,
  have h₁ := nat.le_ceil x,
  have h₂ := nat.ceil_lt_add_one hx,
  cases e : ⌈x⌉₊ with n,
  { rw [e, nat.cast_zero] at h₁,
    simp [le_antisymm h₁ hx] },
  { rw [e, nat.cast_succ] at h₁ h₂,
    rw [nat.succ_sub_one],
    exact ⟨by linarith, by linarith, λ _, by linarith⟩ }
end

/-- Finite relative rounding with the optimal simultaneous constant.
    Formulated as a lower bound on success to avoid normalizing errors. -/
theorem round_guess (hq : law q) {M : ℕ} (hm : 0 < M) :
  ∃ a : fin M → Y, ∀ y, q y - (1 - q y) / M ≤ guess a y :=
begin
  let w : Y → ℝ := λ y, ((M : ℝ)+1)*q y,
  have hM : 0 < (M : ℝ) := nat.cast_pos.mpr hm,
  obtain ⟨y₀,hy⟩ := hq.witness,
  have hw : ∀ y, 0 ≤ w y := λ y, mul_nonneg (by linarith) (hq.1 y),
  have b : ∑ y, demand (w y) ≤ M,
  { apply nat.le_of_lt_succ,
    suffices h : ((∑ y, demand (w y) : ℕ) : ℝ) < (M.succ : ℝ), from nat.cast_lt.mp h,
    rw [nat.cast_sum, nat.cast_succ],
    calc
      ∑ y, (demand (w y) : ℝ) < ∑ y, w y :
        sum_lt_sum (λ y _, (bounds (hw y)).2.1)
          ⟨y₀, mem_univ _, (bounds (hw _)).2.2 (mul_pos (by linarith) hy)⟩
      ... = (M : ℝ) + 1 : by simp only [w, ← mul_sum, hq.2, mul_one] },
  obtain ⟨a,ha⟩ := slots (λ y, demand (w y)) b y₀,
  refine ⟨a, λ y, _⟩,
  have h : ((M : ℝ)+1)*q y - 1 ≤ (hits a y : ℝ) :=
    (bounds (hw y)).1.trans (nat.cast_le.mpr (ha y)),
  unfold guess,
  rw [sub_le_iff_le_add, ←add_div, le_div_iff hM],
  linarith
end

lemma law_guess {M : ℕ} (a : fin M → Y) (hm : 0 < M) : law (guess a) :=
begin
  have hc : ∑ y, hits a y = M,
  { have h := fintype.card_congr (equiv.sigma_fiber_equiv a),
    simpa only [hits, fintype.card_sigma, fintype.card_fin] using h },
  split,
  { intro y, unfold guess, exact div_nonneg (nat.cast_nonneg _) (nat.cast_nonneg _) },
  { unfold guess, rw [← sum_div, ← nat.cast_sum, hc, div_self (show (M : ℝ) ≠ 0, from (nat.cast_pos.mpr hm).ne')] }
end

end ds_audit
