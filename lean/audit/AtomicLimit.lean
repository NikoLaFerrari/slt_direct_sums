/-
A compactness argument for one fixed experiment. Finite stages prove bounds
on their own input windows. No choice of a worst global target is assumed.
-/
import .AtomicRisk

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

namespace game
variables {J X Z Y H : Type} [fintype J] {p : X → ℝ}
variables (g : game J X Z Y H)

/-- The finite minimax guarantees are stated on a window before renormalizing. -/
def estimate (p : X → ℝ) (s : finset X) (kept : H → Prop) (b : ℝ) :=
  (∃ a,channel a ∧ ∀ h,kept h → g.window p s a h ≤ mass p s ^ fintype.card J * b) ∧
  ∀ a,channel a → ∃ h,mass p s ^ fintype.card J * b ≤ g.window p s a h

def pure_bound (p : X → ℝ) (s : finset X) (kept : H → Prop) (b : ℝ) :=
  ∃ A : Z → Y, ∀ h,kept h → g.window p s (pure A) h ≤ mass p s ^ fintype.card J * b

variables {L : Type} {F : ultrafilter L} {s : L → finset X} {K : L → H → Prop}
variables {b : L → ℝ} {C : ℝ}

lemma scaled (J : Type) [fintype J] (hp : probability p) (hs : tendsto s (F : filter L) at_top)
    (hb : tendsto b (F : filter L) (nhds C)) :
    tendsto (λ l, mass p (s l) ^ fintype.card J * b l) (F : filter L) (nhds C) :=
begin
  have E : tendsto (mass p) at_top (nhds 1) := hp.2,
  simpa only [one_pow,one_mul] using ((E.comp hs).pow (fintype.card J)).mul hb
end

lemma extract_eventually {U : Type} [nonempty U] {P : L → U → Prop}
    (h : ∀ᶠ i in (F : filter L),∃ u,P i u) :
    ∃ B : L → U,∀ᶠ i in (F : filter L),P i (B i) :=
begin
  have H : ∀ i, ∃ u, (∃ v,P i v) → P i u,
  { intro i, by_cases H : ∃ v,P i v,
    { exact ⟨classical.some H,λ _,classical.some_spec H⟩ },
    { exact ⟨classical.arbitrary U,λ e,false.elim (H e)⟩ } },
  choose B hB using H,
  exact ⟨B,h.mono hB⟩
end

lemma estimate_limit [nonempty Y] (hp : probability p)
    (hs : tendsto s (F : filter L) at_top)
    (hK : ∀ h, ∀ᶠ i in (F : filter L), K i h)
    (hb : tendsto b (F : filter L) (nhds C))
    (h : ∀ᶠ i in (F : filter L), g.estimate p (s i) (K i) (b i)) :
    g.optimum p C :=
begin
  have T := scaled J hp hs hb,
  split,
  { obtain ⟨A,hA⟩ := extract_eventually (h.mono (λ i hi,hi.1)),
    have H : ∀ᶠ i in (F : filter L),channel (A i) := hA.mono (λ i hi,hi.1),
    obtain ⟨q,a,hq,ha,he⟩ := channel_limit H,
    refine ⟨a,ha,λ u,g.window_limit hp ha hs H hq he T u _⟩,
    exact (hA.and (hK u)).mono (λ i hi,hi.1.2 u hi.2) },
  { intros a c ha hc, apply le_of_tendsto T, apply h.mono,
    intros i hi, obtain ⟨u,hu⟩ := hi.2 a ha,
    exact hu.trans ((g.window_cap hp ha _ u).trans (hc u)) }
end

lemma pure_bound_limit [nonempty Y] (hp : probability p)
    (hs : tendsto s (F : filter L) at_top)
    (hK : ∀ h, ∀ᶠ i in (F : filter L), K i h)
    (hb : tendsto b (F : filter L) (nhds C))
    (h : ∀ᶠ i in (F : filter L),g.pure_bound p (s i) (K i) (b i)) :
    ∃ A : Z → Y,g.guarantee p (pure A) C :=
begin
  unfold pure_bound at h,
  obtain ⟨B,hB⟩ := extract_eventually h,
  obtain ⟨q,a,hq,he⟩ := pure_limit F B,
  have H : ∀ᶠ i in (F : filter L),channel (pure (B i)) :=
    eventually_of_forall (λ i,pure_channel _),
  refine ⟨a,λ u,g.window_limit hp (pure_channel a) hs H hq he (scaled J hp hs hb) u _⟩,
  exact (hB.and (hK u)).mono (λ i hi,hi.1 u hi.2)
end

end game

end atomic
end ds_audit
