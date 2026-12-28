/-
Both minima are achieved on the same label alphabet in the two regimes.
A two-point domain suffices, even when the alphabet is infinite.
-/
import .ProfileWitnesses

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve
open symbol

variables {Y : Type} {d : ℝ}

def rich (Y : Type) := nonempty (bool ↪ Y)

def marginal_pair (Y : Type) (d : ℝ) :=
  ∃ (H : Type) (T S : H → bool → Y), function.injective T ∧ function.injective S ∧
      opposite T S ∧ profiles T S d

def augmented_pair (Y : Type) (d : ℝ) :=
  ∃ T S : bool → bool → Y, function.injective T ∧ function.injective S ∧
      opposite T S ∧ augmented T S d

lemma attain_marginal (h : gap Y d) (enough : rich Y) : marginal_pair Y d :=
begin
  let e : bool ↪ Y := classical.choice enough,
  by_cases m : several Y,
  { obtain ⟨a⟩ := three_names m,
    exact ⟨_,_,_,distinct_names a,anchor_names a 0,cross a 0,three_profiles a h⟩ },
  obtain ⟨f,hm⟩ := not_forall.mp m, letI := f,
  have lower := fintype.card_le_of_injective e e.injective,
  rw [fintype.card_bool] at lower,
  have two : fintype.card Y=2 := le_antisymm (nat.le_of_lt_succ (lt_of_not_ge hm)) lower,
  have dist : d=1/8,
  { rcases h with ⟨g,b⟩|⟨i,u⟩,
    { rw [subsingleton.elim g f] at b, norm_num [symbol.n,two] at b,exact b },
    { exact (i.1 (by apply_instance)).elim } },
  exact ⟨_,_,_,distinct_names e,anchor_names e ff,cross e ff,
    binary_profiles e h le_rfl (by rw [dist]; norm_num)⟩
end

lemma attain_augmented (h : gap Y d) (enough : rich Y) :
    augmented_pair Y (enhanced d) :=
begin
  let e : bool ↪ Y := classical.choice enough,
  exact ⟨_,_,distinct_names e,anchor_names e ff,cross e ff,joint_witness e h⟩
end

lemma label_room {X H : Type} {T : H → X → Y} (ns : ∃ x,changes T x) : rich Y :=
begin
  obtain ⟨x,i,j,h⟩ := ns,
  exact ⟨⟨(λ b,if b then T i x else T j x),
    by intros b c a;cases b;cases c;simp [h,h.symm] at *;contradiction⟩⟩
end

lemma at_budget (Y : Type) [fintype Y] (q : ℕ) (h : fintype.card Y ≤ q)
    (enough : rich Y) : 1/(4*(q:ℝ)) ≤ 1/(4*symbol.n Y) :=
begin
  let e : bool ↪ Y := classical.choice enough,
  haveI : nonempty Y := ⟨e ff⟩,
  refine one_div_le_one_div_of_le (mul_pos (by norm_num) (npos Y)) _,
  refine mul_le_mul_of_nonneg_left _ (by norm_num),
  unfold symbol.n,exact_mod_cast h
end

lemma enhanced_le {r : ℝ} (p : 0 ≤ d) (h : d ≤ r) : enhanced d ≤ enhanced r :=
by unfold enhanced; exact add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_left p h 2) (by norm_num)) _

end curve
end agnostic
end ds_audit
