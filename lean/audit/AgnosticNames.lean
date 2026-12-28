/-
Q3, follow the name and predict constants exactly.
-/
import .AgnosticWeights

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

def matched (T : H → X → Y) (z : X × Y) := ∃ h, T h z.1 = z.2
def follow (T : H → X → Y) [nonempty H] (z : X × Y) :=
  if e : matched T z then T (classical.some e) else T (classical.choice (by apply_instance : nonempty H))

lemma follow_target [nonempty H] (z : X × Y) {h : H} (id : identifying T z.1)
  (hwin : T h z.1 = z.2) : follow T z = T h :=
begin
  have E : matched T z := ⟨h,hwin⟩,
  unfold follow, rw [dif_pos E],
  exact id _ _ ((classical.some_spec E).trans hwin.symm)
end

def name_hit (T : H → X → Y) (h : H) (z : X × Y) : ℝ :=
  if changes T z.1 then reward (T h) z else 0
def const_hit (T : H → X → Y) (h : H) (z : X × Y) : ℝ :=
  if changes T z.1 then 0 else reward (T h) z

lemma main_split (T : H → X → Y) (h : H) :
  reward (T h) = λ z, const_hit T h z + name_hit T h z :=
by funext z; by_cases hz : changes T z.1; simp [name_hit,const_hit,hz]

lemma follow_point [nonempty H] (id : ∀ x, changes T x → identifying T x)
    (h : H) (z u : X × Y) :
  const_hit T h u + name_hit T h z * name_hit T h u ≤ reward (follow T z) u :=
begin
  by_cases hu : changes T u.1,
  { by_cases hz : changes T z.1 ∧ T h z.1 = z.2,
    { rw [follow_target z (id _ hz.1) hz.2],
      simp [const_hit,name_hit,hz.1,hu,reward,hit,hz.2] },
    { have hs : name_hit T h z = 0,
      { unfold name_hit, split_ifs with hc,
        { simp [reward,hit_no (show T h z.1 ≠ z.2, from λ e, hz ⟨hc,e⟩)] },
        { exact rfl } },
      rw [hs,zero_mul,add_zero], simp only [const_hit,if_pos hu],
      exact nat.cast_nonneg _ } },
  { have he : ∀ i j, T i u.1 = T j u.1 := λ i j, by_contradiction (λ ne,hu ⟨i,j,ne⟩),
    have hf : follow T z u.1 = T h u.1,
    { unfold follow, split_ifs; exact he _ _ },
    simp [reward,hit,name_hit,const_hit,hu,hf] }
end

theorem single_partition [nonempty H] (id : ∀ x, changes T x → identifying T x) :
  quarter T (follow T) :=
begin
  intros s q hq h,
  have lower : ∀ z, wt s q (λ u,const_hit T h u + name_hit T h z*name_hit T h u) ≤
                  wt s q (reward (follow T z)) := λ z,wt_le s hq (follow_point id h z),
  have step := wt_le s hq lower,
  simp_rw [wt_add,wt_scale] at step,
  rw [wt_const, show (λ z,name_hit T h z*wt s q (name_hit T h)) =
                  (λ z,wt s q (name_hit T h)*name_hit T h z),
            from funext (λ z, mul_comm _ _), wt_scale] at step,
  rw [main_split T h,wt_add],
  linarith only [step,sq_nonneg (mass s q-2*wt s q (name_hit T h))]
end
end agnostic
end ds_audit
