/-
Posterior optimality with blanks. An alternative may use an independent seed
whose law is invariant under the same renamings.
-/
import .VotePrior

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I Z Y : Type} [fintype I] [fintype Z] [fintype Y]

lemma marked_shift (π : equiv.perm Z) (t : ℝ) (w : Z → ℝ)
    (f : (I → option Z) → ℝ) :
   avg (samples (marked t (w ∘ π))) (λ x,f (turn π x)) =
     avg (samples (marked t w)) f :=
begin
  rw [←word_shift π.option_congr (marked t w) f],
  have e : marked t (w ∘ π) = marked t w ∘ π.option_congr :=
    by funext a; cases a; refl,
  rw [e], refl
end

lemma rename_value (π : equiv.perm Z) (d : ℝ) (w : Z → ℝ) (a : option Z) :
  marked d w (option.map π a) = marked d (w ∘ π) a :=
by cases a; refl

variables [nonempty I]

def eligible (x : I → option Z) (b : option Z) := b=none ↔ drop x=none

lemma beats_other {t : ℝ} {w : Z → ℝ} (ht : 0 ≤ t) (hw : ∀ i,0 ≤ w i)
    (d : ℝ) (x : I → option Z) (b : option Z) (h : eligible x b) :
    0 ≤ ∑ π : equiv.perm Z, samples (marked t (w ∘ π)) x *
      (marked d (w ∘ π) (drop x)-marked d (w ∘ π) b) :=
begin
  cases e : drop x with a, { rw [h.mpr e], simp },
  cases b with k,
  { have z := h.mp rfl, rw [e] at z, contradiction },
  { exact vote_margin ht hw x a k (most e k) }
end

def reward (t d : ℝ) (w : Z → ℝ) (q : Y → ℝ)
    (F : (I → option Z) → Y → option Z) :=
  avg (samples (marked t w)) (λ x,avg q (λ y,marked d w (F x y)))

lemma reward_shift {R : equiv.perm Z → equiv.perm Y} {q : Y → ℝ}
    (hq : ∀ π, q ∘ R π = q)
    {F : (I → option Z) → Y → option Z}
    (hF : ∀ π x y, F (turn (π : equiv.perm Z) x) (R π y) = option.map π (F x y))
    (t d : ℝ) (w : Z → ℝ) (π : equiv.perm Z) :
    reward t d (w ∘ π) q F = reward t d w q F :=
begin
  unfold reward, rw [←marked_shift π t w],
  apply avg_map, intro x,
  rw [←exchange (R π) q (λ y, marked d w (F (turn π x) y)),hq],
  apply avg_map, intro y, simp only [function.comp_apply,hF,rename_value]
end

lemma reward_bound {t : ℝ} {w : Z → ℝ} (ht : 0 ≤ t) (hw : ∀ i,0 ≤ w i)
    (d : ℝ) {q : Y → ℝ} (h : law q)
    {F : (I → option Z) → Y → option Z}
    (hvalid : ∀ x y, eligible x (F x y)) :
    0 ≤ ∑ π : equiv.perm Z, (reward t d (w ∘ π) q (λ (x : I → option Z) y,drop x) -
                                  reward t d (w ∘ π) q F) :=
begin
  unfold reward,
  simp_rw [←avg_sub],
  have E : ∀ (v : Z → ℝ) x, samples (marked t v) x *
      avg q (λ y,marked d v (drop x) - marked d v (F x y)) =
     avg q (λ y,samples (marked t v) x * (marked d v (drop x) - marked d v (F x y))) :=
    by intros v x; rw [avg_scale],
  have expand : ∀ (u : (I → option Z) → ℝ) f, avg u f = ∑ x, u x*f x := λ _ _,rfl,
  simp_rw [expand],
  rw [sum_comm],
  refine sum_nonneg (λ x _, _),
  simp_rw [E],
  rw [←avg_sum (λ (π : equiv.perm Z) y, samples (marked t (w ∘ π)) x *
    (marked d (w ∘ π) (drop x) - marked d (w ∘ π) (F x y)))],
  exact (avg_const h 0).symm.le.trans (avg_le h (λ y,beats_other ht hw d x _ (hvalid x y)))
end

def income (I : Type) [fintype I] [nonempty I] (t d : ℝ) (w : Z → ℝ) :=
  avg (samples (marked t w)) (λ x : I → option Z,marked d w (drop x))

lemma dominate {t : ℝ} {w : Z → ℝ} (ht : 0 ≤ t) (hw : ∀ i,0 ≤ w i)
    (d : ℝ) {q : Y → ℝ} (h : law q)
    {R : equiv.perm Z → equiv.perm Y} (hq : ∀ π, q ∘ R π = q)
    {F : (I → option Z) → Y → option Z}
    (hF : ∀ π x y, F (turn (π : equiv.perm Z) x) (R π y) = option.map π (F x y))
    (hvalid : ∀ x y, eligible x (F x y)) :
    reward t d w q F ≤ income I t d w :=
begin
  have B := reward_bound ht hw d h hvalid,
  have ge : ∀ (π : equiv.perm Z) (x : I → option Z) (y : Y),
    (λ (z : I → option Z) (s : Y),drop z) (turn π x) (R π y) =
      option.map π ((λ (z : I → option Z) (s : Y),drop z) x y) :=
    λ π x y,drop_rename π.injective x,
  simp_rw [reward_shift hq ge t d w,reward_shift hq hF t d w] at B,
  rw [sum_const,card_univ,nsmul_eq_mul] at B,
  have e : reward t d w q (λ (x : I → option Z) y,drop x) = income I t d w :=
    by unfold reward income; simp_rw [avg_const h],
  rw [e] at B,
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right B (len_pos _))
end

lemma dominate_simple {t : ℝ} {w : Z → ℝ} (ht : 0 ≤ t) (hw : ∀ i,0 ≤ w i)
    (d : ℝ) {F : (I → option Z) → option Z}
    (hF : ∀ (π : equiv.perm Z) x, F (turn π x) = option.map π (F x))
    (hvalid : ∀ x, eligible x (F x)) :
    avg (samples (marked t w)) (λ x,marked d w (F x)) ≤ income I t d w :=
begin
  have h : law (λ _ : unit,(1:ℝ)) := ⟨λ _,zero_le_one,by simp⟩,
  have r : ∀ _π : equiv.perm Z, ((λ _ : unit,(1:ℝ)) ∘ equiv.refl unit) = (λ _,1) :=
    λ _,rfl,
  have v := @dominate I Z unit _ _ _ _ _ _ ht hw d _ h (λ π,equiv.refl _) r
    (λ x y,F x) (λ π x y,hF π x) (λ x y,hvalid x),
  unfold reward at v, simp_rw [avg_const h] at v, exact v
end

end mode

end agnostic
end ds_audit
