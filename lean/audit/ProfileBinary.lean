/-
The second sample separates a two-concept identifying class from every
class with an agreement. A constant input is unnecessary for the lower bound.
-/
import .ProfileReports

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve
open symbol

variables {Y H K X U V : Type} {T : H → X → Y} {S : K → U → V} {u v r : ℝ}

lemma repeated (bad : ¬∀ z,identifying S z) (g : value S 2 v) : 4/27 ≤ v :=
begin
  rw [value_eq,at_two] at g,
  refine inf_case g _,
  rintro w ⟨L,hL⟩,
  obtain ⟨x,hx⟩ := not_forall.mp bad,
  obtain ⟨i,hi⟩ := not_forall.mp hx,
  obtain ⟨j,hj⟩ := not_forall.mp hi,
  obtain ⟨eq,ne⟩ := not_imp.mp hj,
  have diff : ¬∀ z,S i z = S j z := λ h,ne (funext h),
  obtain ⟨a,ha⟩ := not_forall.mp diff,
  by_cases h : L (obs S i x) (obs S i x) a = S i a,
  { apply fixed_obstruction hL x a j,
    rw [show obs S j x = obs S i x,by simp [obs,eq],h],exact ha },
  exact fixed_obstruction hL x a i h
end

lemma binary_possible [nonempty H] (ns : ∃ x,changes T x) (all : ∀ x,identifying T x)
    (inj : function.injective T) (small : ¬several H) : value T 2 (1/8) :=
begin
  obtain ⟨f,h⟩ := not_forall.mp small,letI := f,
  have two : fintype.card H=2 := le_antisymm (nat.le_of_lt_succ (lt_of_not_ge h)) (two_names ns),
  have a := two_value ((observe_symbol inj (λ x _,all x) ns (or.inr all)).1 f),
  rw [value_eq,at_two],rw [two] at a,norm_num [alpha] at a,exact a
end

lemma binary_gap [nonempty H] (op : opposite T S) (inj : function.injective T)
    (small : ¬several H) (pair : close_at T S 2 r) : 5/216 ≤ r :=
begin
  obtain ⟨a,b,ha,hb,e⟩ := pair,
  have k := symbol.unique ha (binary_possible op.1 op.2.1 inj small),
  exact (show 5/216 ≤ b-a,by linarith only [k,repeated op.2.2 hb]).trans
    ((le_abs_self _).trans e)
end

lemma binary_budget [fintype Y] (op : opposite T S) (inj : function.injective T)
    (few : fintype.card Y ≤ 2) : ¬several H :=
begin
  obtain ⟨x,h⟩ := op.1,
  let f : H → Y := λ i,T i x,
  have p : function.injective f := λ i j a,inj (op.2.1 x i j a),
  letI := fintype.of_injective f p,
  exact λ g,by have a := g (by apply_instance);
    have b := fintype.card_le_of_injective f p; linarith only [a,b,few]
end

end curve
end agnostic
end ds_audit
