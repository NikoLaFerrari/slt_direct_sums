/-
For exactly two identifying names the ordered blank rule keeps the two-observation minimax excess at 1/8, including arbitrary unused labels.
-/
import .SymbolCharge

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace symbol
open duo

variables [fintype H] [nonempty H]

lemma last_square {M t P Q U : ℝ} (ht : 0 ≤ t) (hm : t ≤ M)
  (eq : P+Q=M-t)
  (h : 2*(M+t)*(P^2+Q^2)+t^2*(M-t) ≤ 2*U+(M-t)^2/8*t) :
  M^2*P-U ≤ 1/8*M^3 :=
begin
  have E : Q=M-t-P := by linarith only [eq], subst Q,
  have hM := ht.trans hm,
  rcases (add_nonneg hM ht).eq_or_lt with z|p,
  { have hz : M=0 := by linarith only [z,hm,ht],
    have tz : t=0 := by linarith only [z,hm,ht],
    subst M, subst t, linarith only [h] },
  have A : 0 ≤ 2*M^3-(M+t)*(M-t)^2 :=
    by linarith only [pow_nonneg hM 3,mul_nonneg (sq_nonneg M) ht,
          mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hm)],
  apply le_of_mul_le_mul_left _ p,
  linarith only [mul_le_mul_of_nonneg_left h p.le,mul_nonneg ht A,
     sq_nonneg (M^2-2*(M+t)*(P-(M-t-P)))]
end

lemma binary_upper (inj : function.injective T) (id : ∀ x,identifying T x)
    (all : ∀ x,changes T x) (size : fintype.card H=2) :
   ∃ F, guarantee2 T F (1/8) :=
begin
  let i := classical.choice (by apply_instance : nonempty H),
  obtain ⟨j,_,_,names⟩ := other size i,
  refine ⟨improve T i j, _⟩,
  intros I z s q hq h,
  let f := λ k,index T (z k),
  let w := λ u,bin s q f (some u),
  let t := bin s q f none,
  let M := mass s q,
  have hw : ∀ u,bin s q (λ k,index T (z k)) (some u) = w u := λ _,rfl,
  have ht : bin s q (λ k,index T (z k)) none=t := rfl,
  have hn : 0 ≤ t := bin_nn hq _,
  have nn : ∀ u,0 ≤ w u := λ _,bin_nn hq _,
  have sum : ∑ u,w u=M-t := combined s q f,
  have sm : t ≤ M := sub_nonneg.mp (sum ▸ (finset.sum_nonneg (λ u _,nn u))),
  have A : w i+w j=M-t := by rw [← names,sum],
  have win : test s q z (T i)+test s q z (T j)=M-t :=
    by rw [ordinary_score inj id all,ordinary_score inj id all,hw,hw,A],
  have B := total_compare hq T i j (M-t) win,
  rw [ordinary_payoff inj id all i s q z t w ht hw,ordinary_payoff inj id all j s q z t w ht hw,ht] at B,
  obtain ⟨l,_,_,choice⟩ := other size h,
  have eq : w h+w l = M-t := by rw [← choice,sum],
  change M^2*test s q z (T h)-payoff s q z (improve T i j) ≤ 1/8*M^3,
  rw [ordinary_score inj id all,hw],
  apply last_square hn sm eq,
  rw [choice] at B,
  change w i+w j=mass s q-t at A,
  dsimp only [M] at B ⊢,
  linarith only [B,congr_arg (has_mul.mul (t^2)) A]
end

end symbol

end agnostic
end ds_audit
