/-
A finite penalty test for a law maximizing the empirical process across
all feasible mass transfers. Every maximizing sign selection is allowed.
-/
import .TransferScore

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

variables {I Z H : Type} [fintype Z] [fintype I] [fintype H] [nonempty H]
variables {T : H → Z → ℝ} {p r : Z → ℝ} {x : Z} {h b a : ℝ} {S : (I → Z) → bool}

def balanced (T : H → Z → ℝ) (r : Z → ℝ) (x : Z) (b a : ℝ) :=
  ∀ j,T j x=b ∧ avg r (T j)=a

def drift (b a : ℝ) (S : (I → Z) → bool) (z : I → Z) := (b-a)*sign (S z)

lemma signed_limit (bt : bounded T) (hr : law r) (u : balanced T r x b a) (s : bool) :
    -1 ≤ (b-a)*sign s ∧ (b-a)*sign s ≤ 1 :=
begin
  let j : H := classical.choice ‹nonempty H›,obtain ⟨e,g⟩ := u j,
  have lower : (0:ℝ) ≤ avg r (T j) :=
    (avg_const hr 0).symm.trans_le (avg_le hr (λ y,(bt j y).1)),
  have upper : avg r (T j) ≤ 1 :=
    (avg_le hr (λ y,(bt j y).2)).trans_eq (avg_const hr 1),
  cases s;norm_num [sign];split;linarith only [lower,upper,e,g,(bt j x).1,(bt j x).2]
end

lemma stable_drift (bt : bounded T) (hr : law r) (u : balanced T r x b a)
    (S : (I → Z) → bool) : stable (drift b a S) 2 :=
begin
  intros i z c d,unfold drift,
  linarith only [(signed_limit bt hr u (S (function.update z i c))).2,
    (signed_limit bt hr u (S (function.update z i d))).1]
end

lemma center_gain (u : balanced T r x b a) (w : ∀ z,wins T p z (S z))
    (h : ℝ) (z : I → Z) :
    score T p z+len I*h*drift b a S z ≤ score T (move p r x h) z :=
begin
  obtain ⟨j,g⟩ := w z,
  refine le_trans _ (dominates T (move p r x h) z (S z) j),
  rw [g,drift],unfold centered,rw [move_avg,(u j).1,(u j).2],exact le_of_eq (by ring)
end

def improvement (T : H → Z → ℝ) (p r : Z → ℝ) (x : Z) (b a : ℝ) (S : (I → Z) → bool) :=
    slope p r x (score T p) (drift b a S)

theorem shift_bound (hp : law p) (hr : law r) (bt : bounded T) (u : balanced T r x b a)
    (w : ∀ z,wins T p z (S z)) (lo : 0 ≤ h) (hi : h ≤ p x) :
    experiment I T p + h*improvement T p r x b a S - (3*(len I)^2-len I)*h^2 ≤
      experiment I T (move p r x h) :=
uniform_remainder hp hr lo hi (stable_score bt p) (stable_drift bt hr u S) (center_gain u w h)

theorem optimizer (hp : law p) (hr : law r) (bt : bounded T) (u : balanced T r x b a)
    (w : ∀ z,wins T p z (S z)) (pos : 0 < p x)
    {k : ℝ} (opt : ∀ h : ℝ,0 ≤ h → h ≤ p x →
      experiment I T (move p r x h) ≤ experiment I T p+h*k) :
    improvement T p r x b a S ≤ k :=
necessary hp hr pos (stable_score bt p) (stable_drift bt hr u S)
  (λ h _ _,center_gain u w h) opt

end transfer
end ds_audit
