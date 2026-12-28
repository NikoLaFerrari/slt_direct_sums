/-
A repeated common observation costs 4/27. An infinite identifying set costs 1/4.
-/
import .SymbolLower
import .SymbolTwo
import .AgnosticThree

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace symbol
open duo

variables {v : ℝ} {F : learner X Y}

lemma fixed_obstruction (gu : guarantee2 T F v) (x y : X) (h : H)
   (miss : F (obs T h x) (obs T h x) y ≠ T h y) : (4:ℝ)/27 ≤ v :=
begin
  let u := obs T h x, let w := obs T h y,
  let z : bool → X × Y := λ i,if i then w else u,
  let q : bool → ℝ := λ i,if i then 1 else 2,
  have no : hit (F u u) w=0 := hit_no miss,
  have g := gu bool z [ff,tt] q (by intro i; cases i; norm_num [q]) h,
  have hitu : hit (T h) u=1 := own T h x,
  have hitw : hit (T h) w=1 := own T h y,
  norm_num [mass,wt_cons,wt_nil,z,q,reward,hitu,hitw,no] at g,
  have le : ∀ (f : X → Y) r, (hit f r:ℝ) ≤ 1 :=
     λ f r,by exact_mod_cast hit_le f r,
  linarith only [g,le (F u u) u,le (F u w) u,le (F u w) w,le (F w u) u,le (F w u) w,
                  le (F w w) u,le (F w w) w]
end

lemma fixed_lower (t : tracks T) (gu : guarantee2 T F v) : (4:ℝ)/27 ≤ v :=
begin
  obtain ⟨_,⟨x,hx⟩,⟨y,i,j,ne⟩⟩ := t,
  by_cases e : F (obs T i x) (obs T i x) y = T i y,
  { apply fixed_obstruction gu x y j,
    rw [show obs T j x=obs T i x,by simp [obs,equal_at hx j i],e],
    exact ne },
  exact fixed_obstruction gu x y i e
end

lemma finite_symbols [fintype H] [nonempty H] (gu : guarantee2 T F v)
  (x : X) (inj : function.injective T) (id : identifying T x) :
    alpha (n H) ≤ v :=
law_lower gu x (λ i,i) (λ i j e,inj (id i j e))

lemma infinite_symbols [infinite H] [nonempty H] (gu : guarantee2 T F v)
  (x : X) (inj : function.injective T) (id : identifying T x) :
    1/4 ≤ v :=
begin
  by_contra hv,
  have gap : 0 < 1-4*v := by linarith,
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(1-4*v)),
  obtain ⟨s,mem,gt⟩ := grow (classical.choice (by apply_instance : nonempty H)) k,
  letI : nonempty ↥s := ⟨⟨_,mem⟩⟩,
  have big : (k:ℝ) < n ↥s,
  { unfold n, rw [fintype.card_coe], exact_mod_cast gt },
  have A := (div_lt_iff gap).mp (hk.trans big),
  have B := law_lower gu x (λ i : ↥s,(i:H)) (λ i j e, subtype.ext (inj (id _ _ e))),
  unfold alpha at B, rw [div_le_iff (by linarith only [npos ↥s] : 0 < 4*n ↥s)] at B,
  linarith only [A,B]
end

/-- The first observation alone gives a quarter for arbitrarily many names. -/
lemma quarter_two [nonempty H] (id : ∀ x, changes T x → identifying T x) :
    ∃ F, guarantee2 T F (1/4) :=
begin
  refine ⟨λ z _,follow T z,_⟩,
  intros I z s q hq h,
  have lower : ∀ i, wt s q (λ k,const_hit T h (z k) +
             name_hit T h (z i)*name_hit T h (z k)) ≤
        wt s q (λ k,reward (follow T (z i)) (z k)) :=
    λ i,wt_le _ hq (λ k,follow_point id h _ _),
  have step := wt_le s hq lower,
  simp_rw [wt_add,wt_scale] at step,
  rw [wt_const,show (λ i,name_hit T h (z i)*wt s q (λ k,name_hit T h (z k))) =
       (λ i,wt s q (λ k,name_hit T h (z k))*name_hit T h (z i)),
       from funext (λ i,mul_comm _ _),wt_scale] at step,
  have pos : 0 ≤ mass s q := wt_nn s hq (λ _,zero_le_one),
  simp_rw [main_split T h,wt_add,wt_const,wt_scale],
  linarith only [mul_le_mul_of_nonneg_left step pos,
     mul_nonneg pos (sq_nonneg (mass s q-2*wt s q (λ k,name_hit T h (z k))))]
end

end symbol

end agnostic
end ds_audit
