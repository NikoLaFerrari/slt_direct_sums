/-
One-observation minimax excess. The learner may return any function.
Every finite law on X × Y is available, including labels unused by the class.
-/
import .AgnosticClassification
import data.fintype.sum
import algebra.order.archimedean

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

/-- Division-free excess bound on independent draws from a finite law. -/
def guarantee (T : H → X → Y) (L : X × Y → X → Y) (v : ℝ) : Prop :=
  ∀ (s : list (X × Y)) (q : X × Y → ℝ), (∀ z, 0 ≤ q z) → ∀ h,
    mass s q * wt s q (reward (T h)) - wt s q (λ z,wt s q (reward (L z))) ≤
      v * (mass s q)^2

/-- An attained upper guarantee and a lower bound against all deterministic learners. -/
def optimum (T : H → X → Y) (v : ℝ) : Prop :=
  (∃ L, guarantee T L v) ∧ ∀ L w, guarantee T L w → v ≤ w

def alpha (q : ℝ) := (q - 1) / (4*q)

variables {v : ℝ}

lemma unit_bound (g : guarantee T L v) (s : list (X × Y)) (h : H) :
  (s.length:ℝ) * (count (T h) s:ℝ) - (pairs L s:ℝ) ≤ v*(s.length:ℝ)^2 :=
begin
  have b := g s (λ _, 1) (λ _,zero_le_one) h,
  rwa [unit_mass,unit_success,unit_learner] at b
end

lemma strict_bound (g : guarantee T L v) (hv : v < 2/7) : below T L :=
begin
  intros s hs h,
  have hh : 0 < (s.length:ℝ) := by exact_mod_cast list.length_pos_of_ne_nil hs,
  have e : 7*((s.length:ℝ)*(count (T h) s:ℝ)) <
     2*((s.length:ℝ)*s.length) + 7*(pairs L s:ℝ),
  { linarith only [unit_bound g s h,mul_lt_mul_of_pos_right hv (pow_pos hh 2)] },
  exact_mod_cast e
end

lemma guarantee_quarter (hL : quarter T L) : guarantee T L (1/4) :=
by intros s q hq h; linarith only [hL s q hq h]

lemma miss_after_shared (g : guarantee T L v) (h : H) (x u : X)
  (miss : L (obs T h x) u ≠ T h u) : 1/4 ≤ v :=
begin
  have no : hit (L (obs T h x)) (obs T h u) = 0 := hit_no miss,
  have e := unit_bound g [obs T h x,obs T h u] h,
  norm_num [count,pairs,own,no] at e,
  have bnd : ∀ f : X → Y, ∀ z, (hit f z:ℝ) ≤ 1 :=
    λ f z, by exact_mod_cast hit_le f z,
  linarith only [e,bnd (L (obs T h x)) (obs T h x),bnd (L (obs T h u)) (obs T h x),
                 bnd (L (obs T h u)) (obs T h u)]
end

theorem shared_lower (g : guarantee T L v) (bad : ¬ ∀ x, identifying T x) : 1/4 ≤ v :=
begin
  obtain ⟨x,hx⟩ := not_forall.mp bad,
  obtain ⟨i,hi⟩ := not_forall.mp hx,
  obtain ⟨j,hj⟩ := not_forall.mp hi,
  obtain ⟨eq,ne⟩ := not_imp.mp hj,
  have diff : ¬∀ z, T i z = T j z := λ h, ne (funext h),
  obtain ⟨u,hu⟩ := not_forall.mp diff,
  by_cases h : L (obs T i x) u = T i u,
  { apply miss_after_shared g j x u, rw [show obs T j x = obs T i x,by simp [obs,eq],h], exact hu },
  { exact miss_after_shared g i x u h }
end

/-- If the learner does not copy an observed label, pick a valid label different
from its answer. The learner also fails to predict the original observation
from either of them when the valid label is distinct. -/
lemma fails_copy (g : guarantee T L v) (x : X) (hx : changes T x) (y : Y)
  (miss : L (x,y) x ≠ y) : 1/4 ≤ v :=
begin
  by_contra hv,
  have hs := strict_bound g (by linarith),
  obtain ⟨i,j,hij⟩ := hx,
  have alt : ∃ h, L (x,y) x ≠ T h x,
  { by_cases same : L (x,y) x = T i x,
    { exact ⟨j,by rw [same]; exact hij⟩ }, { exact ⟨i,same⟩ } },
  obtain ⟨h,hh⟩ := alt,
  have hy : T h x ≠ y,
  { intro e, exact miss (by simpa [obs,e] using copies hs h x) },
  have n₀ : hit (L (x,y)) (x,y) = 0 := hit_no miss,
  have n₁ : hit (L (x,y)) (obs T h x) = 0 := hit_no hh,
  have n₂ : hit (L (obs T h x)) (x,y) = 0 :=
    hit_no (show L (obs T h x) x ≠ y,by rw [copies hs]; exact hy),
  have n₃ : hit (T h) (x,y) = 0 := hit_no hy,
  have e := unit_bound g [(x,y),obs T h x] h,
  norm_num [count,pairs,own,self hs,n₀,n₁,n₂,n₃] at e,
  linarith
end

def support (x : X) (s : finset Y) := s.to_list.map (λ y,(x,y))

lemma wt_support (x : X) (s : finset Y) (q f : X × Y → ℝ) :
  wt (support x s) q f = ∑ y in s,q (x,y)*f (x,y) :=
by simp [wt,support,list.map_map,function.comp,finset.sum_to_list]

lemma wt_one_label (x : X) (s : finset Y) (q : X × Y → ℝ) (f : X → Y) (mem : f x ∈ s) :
  wt (support x s) q (reward f) = q (x,f x) :=
by rw [wt_support]; simp [reward,hit,mem,mul_ite,finset.sum_ite_eq s (f x) (λ y,q (x,y))]

def bias (a : Y) (s : finset Y) (z : X × Y) : ℝ :=
  1 + if a=z.2 then (s.card:ℝ) else 0

lemma bias_total (x : X) (s : finset Y) (a : Y) (mem : a ∈ s) :
  mass (support x s) (bias a s) = 2*(s.card:ℝ) :=
by unfold mass; rw [wt_support]; simp [bias,finset.sum_add_distrib,mem,two_mul]

lemma bias_correct (x : X) (s : finset Y) (a : Y) (mem : a ∈ s)
    (copy : ∀ y, L (x,y) x = y) :
  wt (support x s) (bias a s) (λ z,wt (support x s) (bias a s) (reward (L z))) =
    (s.card:ℝ)^2 + 3*(s.card:ℝ) :=
begin
  rw [wt_support],
  transitivity ∑ y in s, ((1:ℝ) + if a=y then (s.card:ℝ)^2 + 2*(s.card:ℝ) else 0),
  { refine finset.sum_congr rfl _,
    intros y hy, rw [wt_one_label x s _ (L (x,y)) (by rw [copy];exact hy),copy],
    unfold bias, dsimp, split_ifs; ring },
  { simp [finset.sum_add_distrib,mem], ring }
end

lemma lower_on (g : guarantee T L v) (x : X) (hx : changes T x) (h : H) (s : finset Y)
    (mem : T h x ∈ s) : alpha (s.card:ℝ) ≤ v :=
begin
  have pos : 0 < (s.card:ℝ) := by exact_mod_cast finset.card_pos.mpr ⟨_,mem⟩,
  unfold alpha, rw [div_le_iff (by linarith : 0 < 4*(s.card:ℝ))],
  by_cases copy : ∀ y, L (x,y) x = y,
  { have nn : ∀ z : X × Y, 0 ≤ bias (T h x) s z :=
     by intro z; unfold bias; split_ifs; linarith,
    have b := g (support x s) _ nn h,
    rw [bias_total x s _ mem,wt_one_label x s _ _ mem,bias_correct x s _ mem copy] at b,
    simp [bias] at b,
    apply le_of_mul_le_mul_left _ pos, linarith only [b] },
  { obtain ⟨y,hy⟩ := not_forall.mp copy,
    linarith only [mul_le_mul_of_nonneg_right (fails_copy g x hx y hy) pos.le] }
end

theorem finite_lower [fintype Y] (g : guarantee T L v) (x : X) (hx : changes T x) :
    alpha (fintype.card Y) ≤ v :=
begin
  obtain ⟨i,j,hij⟩ := hx,
  exact lower_on g x ⟨i,j,hij⟩ i finset.univ (finset.mem_univ _)
end

lemma grow [infinite Y] (a : Y) (n : ℕ) :
  ∃ s : finset Y, a ∈ s ∧ n < s.card :=
begin
  induction n with n ih,
  { exact ⟨{a},by simp,by simp⟩ },
  obtain ⟨s,mem,gt⟩ := ih,
  obtain ⟨y,hy⟩ := infinite.exists_not_mem_finset s,
  exact ⟨insert y s,finset.mem_insert_of_mem mem,
    by rw [finset.card_insert_of_not_mem hy]; exact nat.succ_lt_succ gt⟩
end

theorem infinite_lower [infinite Y] (g : guarantee T L v) (x : X) (hx : changes T x) :
    1/4 ≤ v :=
begin
  by_contra hv,
  have gap : 0 < 1-4*v := by linarith,
  obtain ⟨i,j,hij⟩ := hx,
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(1-4*v)),
  obtain ⟨s,mem,gt⟩ := grow (T i x) n,
  have gt' : (n:ℝ) < (s.card:ℝ) := by exact_mod_cast gt,
  have e := (div_lt_iff gap).mp (hn.trans gt'),
  have pp : 0 ≤ (n:ℝ) := nat.cast_nonneg _,
  have a := lower_on g x ⟨i,j,hij⟩ i s mem,
  unfold alpha at a, rw [div_le_iff (by linarith : 0 < 4*(s.card:ℝ))] at a,
  linarith only [a,e]
end

end agnostic
end ds_audit
