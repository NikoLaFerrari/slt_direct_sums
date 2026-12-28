/-
The two risk comparisons in the deterministic mode argument, derived from
the product law of the actual word. The default mass is left unrestricted.
-/
import .VoteSupport

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {Z : Type} [fintype Z] [nonempty Z] {n : ℕ} [nonempty (fin n)]
variables {t L : ℝ} {w : Z → ℝ}

lemma marked_total (h : law (marked t w)) : ∑ a,w a=1-t :=
begin
  have E := h.2, rw [fintype.sum_option] at E,
  simp only [with_none,with_name] at E, linarith only [E]
end

lemma mean_total (h : law (marked t w)) : len Z*mean w=1-t :=
(flat_scale w).trans (marked_total h)

lemma raw_square (h : law (marked t w)) :
    ∑ a,w a^2=variance w + (1-t)*mean w :=
begin
  have E : ∀ a,w a^2=(deviation w a)^2+deviation w a*mean w+w a*mean w :=
    λ a,by unfold deviation; ring,
  simp_rw [E,sum_add_distrib,←sum_mul,center_sum,marked_total h,zero_mul,add_zero], refl
end

def regret (n : ℕ) [nonempty (fin n)] (t d : ℝ) (w : Z → ℝ) (a : Z) :=
  w a-income (fin n) t d w

theorem first_risk (h : law (marked t w)) (d : ℝ) (a : Z) :
   regret n t d w a ≤ deviation w a + t^n*(mean w-d) - series n t*variance w :=
begin
  have g : t^n*d+series n t*∑ b,w b^2 ≤ income (fin n) t d w := first_estimate h d,
  rw [raw_square h] at g,
  have J := congr_arg (λ v : ℝ,v * mean w) (series_mul n t),
  dsimp only at J, unfold regret deviation,
  linarith only [J,g]
end

theorem second_risk (hn : 3≤n) (h : law (marked t w)) (lim : cap_mode (fin n) Z L)
    (d : ℝ) (a : Z) : ∃ c : ℝ, 1/2 ≤ c ∧ c ≤ 1 ∧ (n:ℝ)*(1-c)^2 ≤ 1 ∧
   regret n t d w a ≤ L+t^(n-1)*(t*(mean w-d)-n*c*variance w) :=
begin
  have en : len (fin n)=(n:ℝ) := by simp [len],
  have hn' : 1 < len (fin n) := by rw [en]; exact_mod_cast (show 1<n,by omega),
  obtain ⟨c,l,u,v,g⟩ := improvement_bound hn' w,
  rw [en] at v g,
  refine ⟨c,l,u,v,_⟩,
  have e := hybrid_eq t d w (fin n),
  rw [fintype.card_fin] at e,
  have kt : 0 ≤ t := h.1 none,
  have B := mul_le_mul_of_nonneg_left g (pow_nonneg kt (n-1)),
  have f := full_bound h a lim,
  have r := hybrid_below h d (fin n),
  have j : t^n=t*t^(n-1) := by rw [←pow_succ,nat.sub_add_cancel (by omega : 1≤n)],
  rw [j] at e, unfold regret,
  linarith only [e,B,f,r]
end

end mode

end agnostic
end ds_audit
