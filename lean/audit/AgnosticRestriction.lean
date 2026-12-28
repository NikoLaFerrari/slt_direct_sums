/-
Coding correct partial assignments for arbitrary product laws.
An observation carrying any wrong symbol has zero comparator success.
-/
import .AgnosticBilling
import .AgnosticThree

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

open tab
abbreviation pair_record (X Y : Type) := (X × X) × (Y × Y)

def axis_tag (T : H → X → Y) (h : H × H) (u : pair_record X Y) : tab :=
  if tensor T h u.1 = u.2 then
    if changes T u.1.1 then (if changes T u.1.2 then c else a)
    else (if changes T u.1.2 then b else fixed)
  else miss

lemma axis_correct (T : H → X → Y) (h : H × H) (u : pair_record X Y) :
  reward (tensor T h) u = comparator (axis_tag T h u) :=
by unfold axis_tag; split_ifs; simp [comparator,active,reward,hit,*]

lemma read_fixed {h : H × H} {u : pair_record X Y} (e : axis_tag T h u = fixed) :
  tensor T h u.1 = u.2 ∧ ¬changes T u.1.1 ∧ ¬changes T u.1.2 :=
by unfold axis_tag at e; split_ifs at e; try {contradiction}; exact ⟨by assumption,by assumption,by assumption⟩
lemma read_a {h : H × H} {u : pair_record X Y} (e : axis_tag T h u = a) :
  tensor T h u.1 = u.2 ∧ changes T u.1.1 ∧ ¬changes T u.1.2 :=
by unfold axis_tag at e; split_ifs at e; try {contradiction}; exact ⟨by assumption,by assumption,by assumption⟩
lemma read_b {h : H × H} {u : pair_record X Y} (e : axis_tag T h u = b) :
  tensor T h u.1 = u.2 ∧ ¬changes T u.1.1 ∧ changes T u.1.2 :=
by unfold axis_tag at e; split_ifs at e; try {contradiction}; exact ⟨by assumption,by assumption,by assumption⟩
lemma read_c {h : H × H} {u : pair_record X Y} (e : axis_tag T h u = c) :
  tensor T h u.1 = u.2 ∧ changes T u.1.1 ∧ changes T u.1.2 :=
by unfold axis_tag at e; split_ifs at e; try {contradiction}; exact ⟨by assumption,by assumption,by assumption⟩

def preserves (T : H → X → Y) (K : pair_record X Y → H × H)
    (o : H × H → option bool) : Prop :=
  ∀ (h : H × H) (z : pair_record X Y), tensor T h z.1 = z.2 →
    (changes T z.1.1 → T (K z).1 = T h.1) ∧
    (changes T z.1.2 → T (K z).2 = T h.2) ∧
    (changes T z.1.1 → ¬changes T z.1.2 → o h=some tt → T (K z).2 = T h.2) ∧
    (¬changes T z.1.1 → changes T z.1.2 → o h=some ff → T (K z).1 = T h.1)

variables {K : pair_record X Y → H × H} {o : H × H → option bool}

lemma full_hit (k h : H × H) (u : pair_record X Y)
  (eq : tensor T h u.1 = u.2) (e₁ : T k.1 = T h.1) (e₂ : T k.2 = T h.2) :
  tensor T k u.1 = u.2 :=
by rw [←eq]; simp [tensor,e₁,e₂]

lemma point_hit (pr : preserves T K o) (h : H × H) (z u : pair_record X Y)
    (cov : covers (o h) (axis_tag T h z) (axis_tag T h u)) : tensor T (K z) u.1 = u.2 :=
begin
  rcases cov with hf|⟨alive,step⟩,
  { obtain ⟨eq,hx,hy⟩ := read_fixed hf,
    rw [←eq], exact prod.ext (equal_at hx _ _) (equal_at hy _ _) },
  have eq : tensor T h u.1 = u.2 :=
    alive.elim (λ e,(read_a e).1) (λ bc,bc.elim (λ e,(read_b e).1) (λ e,(read_c e).1)),
  rcases step with full|⟨az,out⟩|⟨bz,out⟩,
  { obtain ⟨e,fx,fy⟩ := read_c full,
    exact full_hit _ h u eq ((pr h z e).1 fx) ((pr h z e).2.1 fy) },
  { obtain ⟨e,fx,fy⟩ := read_a az,
    have left := (pr h z e).1 fx,
    rcases out with au|edge,
    { rw [←eq], exact prod.ext (congr_fun left _) (equal_at (read_a au).2.2 _ _) },
    { exact full_hit _ h u eq left ((pr h z e).2.2.1 fx fy edge) } },
  { obtain ⟨e,fx,fy⟩ := read_b bz,
    have right := (pr h z e).2.1 fy,
    rcases out with bu|edge,
    { rw [←eq], exact prod.ext (equal_at (read_b bu).2.1 _ _) (congr_fun right _) },
    { exact full_hit _ h u eq ((pr h z e).2.2.2 fx fy edge) right } }
end

lemma to_upper (pr : preserves T K o) (v : ℝ) (cost : ∀ h,bound (o h)=v) :
  guarantee (tensor T) (λ z,tensor T (K z)) v :=
begin
  intros s q hq h,
  have lower : ∀ z u, lower_bit (o h) (axis_tag T h z) (axis_tag T h u) ≤
                  reward (tensor T (K z)) u,
  { intros z u, unfold lower_bit, split_ifs with cov,
    { rw [reward,hit_yes (point_hit pr h z u cov)], simp }, { exact nat.cast_nonneg _ } },
  have us := upper_game s q (axis_tag T h) (o h),
  rw [cost] at us,
  have E : reward (tensor T h) = λ z,comparator (axis_tag T h z) :=
    funext (axis_correct T h),
  have inner : ∀ z,
    wt s q (λ u,lower_bit (o h) (axis_tag T h z) (axis_tag T h u)) ≤
      wt s q (reward (tensor T (K z))) :=
     λ z, wt_le s hq (lower z),
  rw [E], refine le_trans (sub_le_sub_left _ _) us,
  exact wt_le s hq inner
end

end agnostic
end ds_audit
