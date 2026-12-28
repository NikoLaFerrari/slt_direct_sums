/-
The target determines the observation and the correct action from the
independent input draws. Only the observation is visible. The same rule is
required at every target. Finite windows carry the original weights.
-/
import .AtomicWord
import .AtomicCompact

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

variables {J X Z Y H : Type} [fintype J] {p : X → ℝ}

structure game (J X Z Y H : Type) :=
(seen : H → (J → X) → Z)
(right : H → (J → X) → Y)

def pure (A : Z → Y) (z : Z) := hit (A z)

lemma pure_channel (A : Z → Y) : channel (pure A) :=
λ _,point_prob _

namespace game
variables (g : game J X Z Y H)

def error (a : Z → Y → ℝ) (h : H) (x : J → X) :=
  1-a (g.seen h x) (g.right h x)

def risk (p : X → ℝ) (a : Z → Y → ℝ) (h : H) :=
  ∑' x : J → X,weight p x * g.error a h x

def window (p : X → ℝ) (s : finset X) (a : Z → Y → ℝ) (h : H) :=
  ∑ x in box J s,weight p x * g.error a h x

def guarantee (p : X → ℝ) (a : Z → Y → ℝ) (C : ℝ) :=
  ∀ h,g.risk p a h ≤ C

def floor_bound (p : X → ℝ) (C : ℝ) :=
  ∀ a b,channel a → g.guarantee p a b → C ≤ b

def optimum (p : X → ℝ) (C : ℝ) :=
  (∃ a,channel a ∧ g.guarantee p a C) ∧ g.floor_bound p C

variables {a q : Z → Y → ℝ}

lemma term_nn (hp : probability p) (ha : channel a) (h : H) (x : J → X) :
    0 ≤ weight p x * g.error a h x :=
mul_nonneg (nn_weight hp x) (sub_nonneg.mpr (prob_unit (ha _) _))

lemma sum_error (hp : probability p) (ha : channel a) (h : H) :
    has_sum (λ x,weight p x * g.error a h x) (g.risk p a h) :=
begin
  have E : ∀ s : finset (J → X), ∑ x in s,weight p x * g.error a h x ≤ 1,
  { intro s,
    refine le_trans (sum_le_sum (λ x _, _)) (prob_cap (word_prob hp J) s),
    exact mul_le_of_le_one_right (nn_weight hp x) (sub_le_self _ ((ha _).1 _)) },
  obtain ⟨v,hv,_⟩ := cap_sum (g.term_nn hp ha h) E,
  exact hv.summable.has_sum
end

lemma window_cap (hp : probability p) (ha : channel a) (s : finset X) (h : H) :
    g.window p s a h ≤ g.risk p a h :=
sum_le_has_sum _ (λ x _,g.term_nn hp ha h x) (g.sum_error hp ha h)

lemma scale_window {s : finset X} (hs : 0 < mass p s) (a : Z → Y → ℝ) (h : H) :
    g.window p s a h =
      mass p s ^ fintype.card J * ∑ x : J → ↥s,weight (condition p s) x *
        g.error a h (λ j, (x j).val) :=
begin
  rw [window,box_sum,mul_sum], refine sum_congr rfl (λ x _,_),
  rw [normalize p hs x,mul_assoc]
end

variables {L : Type} {F : ultrafilter L} {s : L → finset X} {A : L → Z → Y → ℝ}

lemma window_limit (hp : probability p) (ha : channel a)
    (hs : tendsto s (F : filter L) at_top)
    (hA : ∀ᶠ i in (F : filter L),channel (A i))
    (hq : limit_rule F A q) (he : ∀ z y,q z y ≤ a z y)
    {C : ℝ} {M : L → ℝ} (hM : tendsto M (F : filter L) (nhds C))
    (h : H) (b : ∀ᶠ i in (F : filter L),g.window p (s i) (A i) h ≤ M i) :
    g.risk p a h ≤ C :=
begin
  apply le_of_tendsto (g.sum_error hp ha h),
  apply eventually_of_forall, intro u,
  have T : tendsto (λ i,∑ x in u,weight p x * g.error (A i) h x)
       (F : filter L) (nhds (∑ x in u,weight p x * g.error q h x)),
  { apply tendsto_finset_sum, intros x hx,
    exact (tendsto_const_nhds.sub (hq (g.seen h x) (g.right h x))).const_mul (weight p x) },
  refine le_trans (sum_le_sum (λ x _, _)) (le_of_tendsto_of_tendsto T hM _),
  { exact mul_le_mul_of_nonneg_left (sub_le_sub_left (he _ _) _) (nn_weight hp x) },
  obtain ⟨v,hv⟩ := box_covers u,
  filter_upwards [hA, b, (tendsto_at_top.mp hs v)] with i hi hb hi',
  refine le_trans _ hb, exact sum_le_sum_of_subset_of_nonneg (hv _ hi')
    (λ x _ _,g.term_nn hp hi h x)
end

end game

end atomic
end ds_audit
