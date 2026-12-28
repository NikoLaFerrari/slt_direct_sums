/-
For sixteen or more observations, choose a binary gap of 2/n.
-/
import .WitnessAffinity

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I : Type} [fintype I] {g L : ℝ}

lemma coin_product (g : ℝ) (x : I → bool) :
   samples (coin g tt) x * samples (coin g ff) x = ((1-g^2)/4)^fintype.card I :=
begin
  have E : ∀ b,coin g tt b * coin g ff b = (1-g^2)/4 :=
    by intro b; cases b; simp [coin]; ring,
  unfold samples, rw [←prod_mul_distrib], simp_rw [E,prod_const,card_univ]
end

lemma coin_count (I : Type) [fintype I] (g : ℝ) :
   len (I → bool)^2*((1-g^2)/4)^fintype.card I = (1-g^2)^fintype.card I :=
begin
  unfold len, rw [fintype.card_fun,fintype.card_bool,nat.cast_pow,nat.cast_bit0,nat.cast_one,
    pow_right_comm,←mul_pow], congr' 1, ring
end

variables [nonempty I]

lemma opposed {g : ℝ} (lo : 0 ≤ g) (hi : g ≤ 1) (F : (I → bool) → bool) :
   rule_cost (coin g tt) tt F + rule_cost (coin g ff) ff F =
   g * ∑ x,wrong F (samples (coin g tt)) (samples (coin g ff)) x :=
begin
  rw [coin_loss g tt F (coin_law lo hi tt),coin_loss g ff F (coin_law lo hi ff),
    ←sum_add_distrib,mul_sum],
  refine sum_congr rfl _,
  intros x hx, cases e : F x; simp [wrong,e,mul_comm]
end

lemma coin_bound (lim : cap_mode I bool L) (lo : 0 ≤ g) (hi : g ≤ 1)
    (e : 3/4 ≤ (1-g^2)^fintype.card I) : g/4 ≤ L :=
begin
  have hp := coin_law lo hi tt, have hq := coin_law lo hi ff,
  have H := add_le_add (lim _ hp tt) (lim _ hq ff),
  rw [opposed lo hi] at H,
  have B : 0 ≤ (1-g^2)/4 :=
    div_nonneg (by linarith only [mul_nonneg (add_nonneg zero_le_one lo) (sub_nonneg.mpr hi)])
     (by norm_num),
  have a : 1/2 ≤ ∑ x,wrong (modal : (I → bool) → bool)
      (samples (coin g tt)) (samples (coin g ff)) x :=
    test_bound (sample_law hp) (sample_law hq) (pow_nonneg B _) (coin_product g)
      ((coin_count I g).symm ▸ e) modal,
  linarith only [H,mul_le_mul_of_nonneg_left a lo]
end

lemma large_binary (hn : 16 ≤ fintype.card I) (lim : cap_mode I bool L) :
   1/2 ≤ len I*L :=
begin
  have H : 16 ≤ len I := by unfold len; exact_mod_cast hn,
  have p := len_pos I,
  let g := 2/len I,
  have eg : g*len I=2 := div_mul_cancel _ p.ne',
  have h : 0 ≤ g := div_nonneg (by norm_num) p.le,
  have k : g ≤ 1/8 := (div_le_iff p).mpr (by linarith only [H]),
  have s : 3/4 ≤ (1-g^2)^fintype.card I,
  { have E : -2 ≤ -(g^2) := by
      linarith only [mul_nonneg (sub_nonneg.mpr (show g≤1,by linarith only [k]))
        (add_nonneg zero_le_one h)],
    rw [sub_eq_add_neg],
    refine le_trans _ (one_add_mul_le_pow E (fintype.card I)),
    change 3/4 ≤ 1+len I* -(g^2),
    have e : len I*g^2=2*g := by rw [pow_two,←mul_assoc,mul_comm (len I),eg],
    linarith only [e,k] },
  have G := coin_bound lim h (by linarith only [k]) s,
  linarith only [mul_le_mul_of_nonneg_left G p.le,eg]
end

end mode

end agnostic
end ds_audit
