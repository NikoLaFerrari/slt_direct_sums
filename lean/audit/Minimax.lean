/-
An elementary finite minimax implication via squared deficits.
To pass from any response to a single simultaneous rule we normalize
the current positive deficits. Each step raises their squared sum by
at most the number of targets. This avoids a topological minimax import.
-/
import .Posterior

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit

variables {Z H Y : Type} [fintype Z] [fintype Y] [fintype H] [nonempty H]

/-- At each step t and a are the requested and achieved score. -/
lemma deficit_step {t a : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
  (d : ℝ) :
  max (d + (t-a)) 0 ^ 2 ≤ max d 0 ^ 2 + 2 * max d 0 * (t-a) + 1 :=
begin
  have b : (t-a)^2 ≤ 1,
  { linarith only [mul_nonneg (show 0 ≤ 1-(t-a),by linarith)
                           (show 0 ≤ 1+(t-a),by linarith)] },
  have g : 0 ≤ max d 0 := le_max_right _ _,
  have ge : d ≤ max d 0 := le_max_left _ _,
  by_cases h : d + (t-a) ≤ 0,
  { rw [max_eq_right h], linarith only [b,sq_nonneg (max d 0 + (t-a))] },
  { rw [max_eq_left (le_of_not_ge h)],
    linarith only [b,mul_nonneg (sub_nonneg.mpr ge)
      (show 0 ≤ max d 0 + d + 2*(t-a), by linarith)] }
end

def guarantees (w : H → Z → ℝ) (f : H → Z → Y) (t : ℝ) :=
  ∀ π : H → ℝ, law π → ∃ p : Z → Y → ℝ, (∀ z, law (p z)) ∧
    t ≤ ∑ h, π h * score w f p h

variables {w : H → Z → ℝ} {f : H → Z → Y} {t : ℝ}

lemma weighted_response (hg : guarantees w f t) (g : H → ℝ) (hn : ∀ h, 0 ≤ g h) :
  ∃ p : Z → Y → ℝ, (∀ z, law (p z)) ∧
    (∑ h, g h * (t - score w f p h)) ≤ 0 :=
begin
  let m := ∑ h, g h,
  by_cases hm : 0 < m,
  { have hπ : law (λ h, g h / m) := ⟨λ h, div_nonneg (hn _) hm.le,
      by rw [←sum_div, show ∑ h, g h = m, from rfl, div_self hm.ne']⟩,
    obtain ⟨p,hp,hs⟩ := hg _ hπ,
    refine ⟨p,hp,_⟩,
    simp_rw [div_mul_eq_mul_div] at hs,
    rw [←sum_div, le_div_iff hm] at hs,
    simp_rw [mul_sub, sum_sub_distrib, ←sum_mul],
    change m*t - _ ≤ _, linarith },
  { let h₀ : H := classical.choice ‹nonempty H›,
    obtain ⟨p,hp,hs⟩ := hg _ (law_point h₀),
    refine ⟨p,hp,le_of_eq (sum_eq_zero (λ h _, _))⟩,
    have hh : g h ≤ m := single_le_sum (λ i _, hn i) (mem_univ h),
    rw [le_antisymm (hh.trans (le_of_not_gt hm)) (hn h), zero_mul] }
end

lemma deficit_bound (hw : ∀ h, law (w h)) (ht : 0 ≤ t) (ht' : t ≤ 1)
  (hg : guarantees w f t) (n : ℕ) :
  ∃ u : Z → Y → ℝ, (∀ z y, 0 ≤ u z y) ∧ (∀ z, ∑ y, u z y = (n:ℝ)) ∧
    ∑ h, max ((n:ℝ)*t - score w f u h) 0 ^ 2 ≤ (n:ℝ)*fintype.card H :=
begin
  induction n with n ih,
  { refine ⟨λ _ _,0, _, _, _⟩; simp [score] },
  obtain ⟨u,hn,hu,hd⟩ := ih,
  let d : H → ℝ := λ h, (n:ℝ)*t - score w f u h,
  let g : H → ℝ := λ h, max (d h) 0,
  obtain ⟨p,hp,hs⟩ := weighted_response hg g (λ _, le_max_right _ _),
  let v : Z → Y → ℝ := λ z y, u z y + p z y,
  refine ⟨v,λ z y, add_nonneg (hn _ _) ((hp z).1 _), _, _⟩,
  { intro z, simp only [v,sum_add_distrib,hu,(hp z).2,nat.cast_succ] },
  have exact_d : ∀ h, (n.succ : ℝ) * t - score w f v h =
    d h + (t - score w f p h),
  { intro h, simp only [d,v,score,mul_add,sum_add_distrib,nat.cast_succ], ring },
  have step : ∀ h, max ((n.succ : ℝ)*t - score w f v h) 0 ^ 2 ≤
    g h ^ 2 + 2 * (g h * (t - score w f p h)) + 1,
  { intro h, rw [exact_d,← mul_assoc],
    exact deficit_step ht ht' (score_range f hw hp h).1 (score_range f hw hp h).2 (d h) },
  refine le_trans (sum_le_sum (λ h _, step h)) _,
  rw [sum_add_distrib, sum_add_distrib, ←mul_sum, sum_const,card_univ,nsmul_eq_mul,
      mul_one,nat.cast_succ],
  change (∑ h, g h ^ 2) ≤ _ at hd,
  linarith
end

/-- If every randomized kernel has an adversarial target of score at
    most s, a response to each prior cannot guarantee more than s. -/
theorem finite_minimax (hw : ∀ h, law (w h)) (ht : 0 ≤ t) (ht' : t ≤ 1)
  (hg : guarantees w f t) {s : ℝ}
  (hs : ∀ p : Z → Y → ℝ, (∀ z, law (p z)) → ∃ h, score w f p h ≤ s) :
  t ≤ s :=
begin
  by_contra hn,
  have hpos : 0 < t-s := sub_pos.mpr (lt_of_not_ge hn),
  have hsq : 0 < (t-s)^2 := pow_pos hpos 2,
  obtain ⟨n,hN⟩ := exists_nat_gt ((fintype.card H : ℝ)/(t-s)^2),
  have hnn : 0 < (n:ℝ) :=
    lt_of_le_of_lt (div_nonneg (nat.cast_nonneg _) hsq.le) hN,
  rw [div_lt_iff hsq] at hN,
  obtain ⟨u, hn, hu, hd⟩ := deficit_bound hw ht ht' hg n,
  let p : Z → Y → ℝ := λ z y, u z y / n,
  have hp : ∀ z, law (p z) := λ z, ⟨λ y, div_nonneg (hn z y) hnn.le,
    by simp only [p, ←sum_div,hu, div_self hnn.ne']⟩,
  obtain ⟨h,hb⟩ := hs p hp,
  have j : score w f p h = score w f u h / n :=
    by simp only [score,p,← mul_div_assoc, ←sum_div],
  rw [j, div_le_iff hnn] at hb,
  have a : (n:ℝ)*(t-s) ≤ max ((n:ℝ)*t - score w f u h) 0 :=
    (show (n:ℝ)*(t-s) ≤ (n:ℝ)*t - score w f u h, by linarith).trans (le_max_left _ _),
  have b := pow_le_pow_of_le_left (mul_nonneg hnn.le hpos.le) a 2,
  have c : max ((n:ℝ)*t - score w f u h) 0 ^ 2 ≤
    ∑ i, max ((n:ℝ)*t - score w f u i) 0 ^ 2 :=
    by { apply single_le_sum _ (mem_univ h), intros, exact sq_nonneg _ },
  have e := b.trans (c.trans hd),
  linarith only [mul_lt_mul_of_pos_left hN hnn,e]
end

end ds_audit
