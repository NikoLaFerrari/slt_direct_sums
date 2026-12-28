/-
The deterministic rule discarding blanks in the symbol experiment.
The threshold input concerns only the ordinary symbol experiment.
-/
import .VoteVariance
import .ModeCeiling

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {Z : Type} [fintype Z] [nonempty Z] {n : ℕ} [nonempty (fin n)]
variables {t L : ℝ} {w : Z → ℝ}

lemma worst_default (hn : 3≤n) (hz : 1 < len Z)
    (h : law (marked t w)) (lim : cap_mode (fin n) Z L)
    {a b : Z} (lo : ∀ i,w b≤w i) (hi : ∀ i,w i≤w a)
    (low : threshold n ≤ (n:ℝ)*L) :
    regret n t (w b) w a ≤ L :=
begin
  obtain ⟨c,l,u,v,g⟩ := second_risk hn h lim (w b) a,
  rcases (show 0≤t,from h.1 none).eq_or_lt with e|ht,
  { subst t, rwa [zero_pow (show 0<n-1,by omega),zero_mul,add_zero] at g },
  exact (comparison hn ht (marked_at_most h) hz l u v (min_avg lo) (range_y h b)
    (var_two lo hi) (var_one w a) (first_risk h (w b) a) g).2 low
end

lemma discard (hn : 3≤n) (hz : 1 < len Z)
    (h : law (marked t w)) (lim : cap_mode (fin n) Z L)
    (low : threshold n ≤ (n:ℝ)*L) (a b : Z) :
    regret n t (w b) w a ≤ L :=
begin
  obtain ⟨r,_,lo⟩ := exists_min_image univ w univ_nonempty,
  obtain ⟨s,_,hi⟩ := exists_max_image univ w univ_nonempty,
  have top := worst_default hn hz h lim (λ i,lo i (mem_univ i)) (λ i,hi i (mem_univ i)) low,
  exact (sub_le_sub (hi a (mem_univ a)) (income_mono h (lo b (mem_univ b)))).trans top
end

/-- An arbitrary deterministic rule in the name game serves only as a certificate.
For the game with blanks the learner uses a mode, with a fixed default name. -/
theorem remove_blanks (hn : 3≤n) (hz : 1 < len Z)
    (low : threshold n ≤ (n:ℝ)*L) (F : (fin n → Z) → Z)
    (hf : ∀ p : Z → ℝ,law p → ∀ a,rule_cost p a F ≤ L) :
    ∀ (t : ℝ) (w : Z → ℝ), law (marked t w) → ∀ a b, regret n t (w b) w a ≤ L :=
λ t w h a b,discard hn hz h (mode_minimax F hf) low a b

end mode

end agnostic
end ds_audit
