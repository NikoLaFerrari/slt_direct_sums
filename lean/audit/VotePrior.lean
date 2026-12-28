/-
The deterministic mode has minimax excess risk on a finite alphabet.
Use arbitrary real probability vectors and all their permutations.
-/
import .VoteSwap

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I Z Y : Type} [fintype I] [fintype Z] [fintype Y]

lemma len_pos (Z : Type) [fintype Z] [nonempty Z] : 0 < len Z :=
by unfold len; exact nat.cast_pos.mpr fintype.card_pos

lemma exchange (π : equiv.perm Z) (p : Z → ℝ) (f : Z → ℝ) :
   avg (p ∘ π) (f ∘ π) = avg p f :=
@equiv.sum_comp _ _ _ _ _ _ π (λ i,p i*f i)

lemma avg_commute (q : Z → ℝ) (p : Y → ℝ) (f : Z → Y → ℝ) :
    avg q (λ a,avg p (f a)) = avg p (λ b,avg q (λ a, f a b)) :=
begin
  unfold avg, simp_rw [mul_sum],
  rw [sum_comm],
  exact sum_congr rfl (λ y _,sum_congr rfl (λ z _,mul_left_comm _ _ _))
end
lemma avg_map {p : Z → ℝ} (f g : Z → ℝ) (h : ∀ i,f i=g i) :
    avg p f = avg p g := congr_arg (avg p) (funext h)

lemma avg_shift (p : Z → ℝ) (f : Z → ℝ) (x : ℝ) :
   avg p (λ i, f i*x) = avg p f*x :=
by unfold avg; simp_rw [sum_mul, mul_assoc]

lemma law_exchange (π : equiv.perm Z) {p : Z → ℝ} (h : law p) : law (p ∘ π) :=
⟨λ i,h.1 _, (equiv.sum_comp π p).trans h.2⟩

def words (I : Type) (π : equiv.perm Z) : equiv.perm (I → Z) :=
  equiv.arrow_congr (equiv.refl I) π

lemma word_shift (π : equiv.perm Z) (p : Z → ℝ) (f : (I → Z) → ℝ) :
    avg (samples (p ∘ π)) (λ x,f (π ∘ x)) = avg (samples p) f :=
  exchange (words I π) (samples p) f

variables [nonempty I]

def rule_cost (p : Z → ℝ) (a : Z) (F : (I → Z) → Z) :=
  p a - avg (samples p) (λ x,p (F x))

def cap_mode (I Z : Type) [fintype I] [nonempty I] [fintype Z] (L : ℝ) : Prop :=
  ∀ (p : Z → ℝ), law p → ∀ a, rule_cost p a (modal : (I → Z) → Z) ≤ L

lemma posterior {p : Z → ℝ} (hp : law p) (F : (I → Z) → Z) :
  0 ≤ ∑ π : equiv.perm Z,
    (avg (samples (p ∘ π)) (λ x : I → Z, p (π (modal x))) -
     avg (samples (p ∘ π)) (λ x : I → Z, p (π (F x)))) :=
begin
  simp_rw [←avg_sub], unfold avg,
  rw [sum_comm],
  refine sum_nonneg (λ x _, _),
  exact vote_margin (le_refl 0) hp.1 (λ i,some (x i)) (modal x) (F x)
     (most (drop_full x) (F x))
end

lemma mode_minimax {L : ℝ} (F : (I → Z) → Z)
    (h : ∀ p : Z → ℝ,law p → ∀ a,rule_cost p a F ≤ L) :
    cap_mode I Z L :=
begin
  intros p hp a,
  let c := avg (samples p) (λ x : I → Z,p (modal x)),
  have e : ∀ π : equiv.perm Z,
      avg (samples (p ∘ π)) (λ x : I → Z,p (π (modal x))) = c,
  { intro π, dsimp only [c], rw [←word_shift π p],
    exact avg_map _ _ (λ x,congr_arg p (modal_rename π.injective x).symm) },
  have g : ∀ π : equiv.perm Z,
      p a-c-L ≤ avg (samples (p ∘ π)) (λ x : I → Z,p (π (F x))) -
        avg (samples (p ∘ π)) (λ x : I → Z,p (π (modal x))),
  { intro π, rw [e],
    have v := h (p ∘ π) (law_exchange π hp) (π.symm a),
    unfold rule_cost at v,
    simp only [function.comp_apply,equiv.apply_symm_apply] at v, linarith only [v] },
  have lo : ∑ _π : equiv.perm Z, (p a-c-L) ≤ 0,
  { have H := sum_le_sum (λ π (_:π∈univ),g π),
    have G := posterior hp F,
    refine H.trans _,
    rw [sum_sub_distrib] at G ⊢,
    exact sub_nonpos.mpr (sub_nonneg.mp G) },
  rw [sum_const,card_univ,nsmul_eq_mul] at lo,
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right lo (len_pos _))
end

end mode

end agnostic
end ds_audit
