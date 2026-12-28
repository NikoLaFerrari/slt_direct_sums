/-
Convert selector bounds to the exact expected first deviation in
the uniform-convergence experiment. A smaller family inherits the bound.
-/
import .FirstExtra

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace one
open uniform

variables {Z J I : Type} [fintype Z] [fintype J] [fintype I]
variables {p : Z → ℝ} {U V : Z → Prop} {R : Z → Z → Prop} {t : ℝ}

lemma row_loss (hp : law p) (F : Z → J → Prop) (s : Z → J) (z : Z) :
    deviation p F z (s z) = 1 - wt p (agree F s z) :=
begin
  have g : mass p F (s z) = wt p (λ u,F u (s z)) := rfl,
  have k := mass_nn hp F (s z),
  have l : mass p F (s z) ≤ 1 :=
    (wt_mono hp.1 (λ u (a : F u (s z)),trivial)).trans_eq (full hp),
  have h := split_all p (λ u,F u (s z)),
  rw [full hp,←g] at h,
  change deviation p F z (s z) = 1 - wt p (λ u,F u (s z) ↔ F z (s z)),
  unfold deviation,
  by_cases b : F z (s z),
  { simp only [b,iff_true,if_true], rw [abs_of_nonneg (sub_nonneg.mpr l),g] },
  { simp only [b,if_false,iff_false,zero_sub,abs_neg,abs_of_nonneg k],
    dsimp only at h,linarith only [h] }
end

lemma value_credit (hp : law p) (F : Z → J → Prop) (s : Z → J) (t : ℝ) :
    wt (credit p (agree F s) t) (λ _,true) = 2*t-1+chosen p F s :=
begin
  have e : (∑ z,p z*(2*t-1)) = 2*t-1 := by rw [←sum_mul,hp.2,one_mul],
  unfold wt chosen,rw [← e,← sum_add_distrib],
  refine sum_congr rfl (λ z _,_),simp only [if_true,row_loss hp F s z],unfold credit,ring
end

lemma use_budget (hp : law p) [nonempty J] (F : Z → J → Prop) {D : ℝ} (hd : 4 ≤ D)
    (b : ∀ (s : Z → J) (t : ℝ),0 ≤ t → 4*t ≤ 1 →
      wt (credit p (agree F s) t) (cheap p (agree F s) t) ≤ D*t^2) :
    first_value p F ≤ 1-1/D :=
begin
  choose s hs k using (λ z : Z,exists_mem_eq_sup' univ_nonempty (deviation p F z)),
  have eq : first_value p F = chosen p F s := by { unfold first_value chosen,simp_rw [k] },
  let t := 1/D,have g : 0 < D := by linarith,
  have e : D*t=1 := mul_div_cancel' _ g.ne',
  have n : 0 ≤ t := div_nonneg zero_le_one g.le,
  have l := b s t n ((mul_le_mul_of_nonneg_right hd n).trans_eq e),
  have u := split_all (credit p (agree F s) t) (cheap p (agree F s) t),
  rw [value_credit hp] at u,
  have f : wt (credit p (agree F s) t) (λ z,¬cheap p (agree F s) t z) ≤ 0 :=
    expensive hp.1 (λ z a,le_of_not_gt a),
  rw [eq],change _ ≤ 1-t,
  rw [pow_two,←mul_assoc,e,one_mul] at l,linarith only [u,f,l]
end

lemma subfamily (hp : law p) [nonempty I] [nonempty J] (F : Z → J → Prop)
    (G : Z → I → Prop) (h : ∀ j,∃ i,∀ z,F z j ↔ G z i) :
    first_value p F ≤ first_value p G :=
begin
  unfold first_value,refine sum_le_sum (λ z _,mul_le_mul_of_nonneg_left _ (hp.1 _)),
  obtain ⟨j,_,e⟩ := exists_mem_eq_sup' univ_nonempty (deviation p F z),
  obtain ⟨i,d⟩ := h j,rw [e],refine le_trans _ (le_sup' (deviation p G z) (mem_univ i)),
  unfold deviation mass,simp only [d]
end

end one
end ds_audit
