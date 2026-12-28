/-
Transport a finite minimax theorem to one window of a larger experiment.
The reconstruction maps must preserve observations and correct outputs.
A restricted strategy can give the remaining mass to any finite action.
-/
import .AtomicLimit
import .AtomicEmbed

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

variables {J X Z Y H : Type} [fintype J] {p : X → ℝ} {s : finset X}
variables {V R K : Type} [fintype V] [fintype R] [fintype K]

structure model (g : game J X Z Y H) (p : X → ℝ) (s : finset X) (kept : H → Prop)
    (w : K → R → ℝ) (f : K → R → V) :=
(obs : R → Z)
(act : V → Y)
(target : K → H)
(obs_one : function.injective obs)
(act_one : function.injective act)
(onto : ∀ h,kept h → ∃ k,target k = h)
(pos : 0 < mass p s)
(hw : ∀ k,law (w k))
(eq_window : ∀ (a : Z → Y → ℝ) k,
  g.window p s a (target k) = mass p s ^ fintype.card J *
    (1-score w f (λ z y,a (obs z) (act y)) k))

variables {g : game J X Z Y H} {kept : H → Prop} {w : K → R → ℝ} {f : K → R → V}
variables [nonempty R] [nonempty V] (M : model g p s kept w f)

include M
theorem finite_estimate {t : ℝ} (ht : optimal w f t) : g.estimate p s kept (1-t) :=
begin
  have hn := pow_nonneg M.pos.le (fintype.card J),
  split,
  { obtain ⟨b,hb,h⟩ := ht.1,
    obtain ⟨a,ha,e⟩ := lift_rule M.act_one M.obs_one hb,
    refine ⟨a,ha,_⟩, intros u hu, obtain ⟨k,rfl⟩ := M.onto u hu,
    rw [M.eq_window,show (λ z y,a (M.obs z) (M.act y)) = b, from funext (λ z,funext (e z))],
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (h k) _) hn },
  { intros a ha, obtain ⟨b,hb,h⟩ := restrict_rule M.act_one M.obs ha,
    obtain ⟨k,hk⟩ := ht.2 b hb,
    refine ⟨M.target k,_⟩, rw [M.eq_window],
    apply mul_le_mul_of_nonneg_left _ hn, apply sub_le_sub_left, refine le_trans _ hk,
    exact sum_le_sum (λ z _, mul_le_mul_of_nonneg_left (h z (f k z)) ((M.hw k).1 z)) }
end

theorem finite_action {c : ℝ}
    (h : ∃ B : R → V,∀ k,1-score w f (λ z,point (B z)) k ≤ c) :
    g.pure_bound p s kept c :=
begin
  obtain ⟨B,hB⟩ := h,
  obtain ⟨A,hA⟩ := lift_action M.act_one M.obs_one B,
  refine ⟨A,_⟩, intros u hu, obtain ⟨k,rfl⟩ := M.onto u hu,
  have E : (λ z y,pure A (M.obs z) (M.act y)) = (λ z,point (B z)) :=
    funext (λ z,funext (hA z)),
  rw [M.eq_window,E],
  exact mul_le_mul_of_nonneg_left (hB k) (pow_nonneg M.pos.le _)
end

end atomic
end ds_audit
