/-
The two-name exception with a constant input has exact value 4/27.
-/
import .SymbolDefault

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace symbol
open duo

variables [fintype H] [nonempty H] {v : ℝ} {F : learner X Y}

lemma other (size : fintype.card H=2) (i : H) :
   ∃ j, i ≠ j ∧ (∀ k,k=i ∨ k=j) ∧ (∀ f : H → ℝ,∑ h,f h = f i+f j) :=
begin
  obtain ⟨p,q,d,e⟩ := (@finset.card_eq_two H finset.univ _).mp size,
  have cov : ∀ k, k=p ∨ k=q :=
    λ k,by simpa [e] using (finset.mem_univ k),
  rcases cov i with hi|hi,
  { subst i, exact ⟨q,d,cov,λ f,by rw [e]; simp [d]⟩ },
  { subst i, refine ⟨p,ne.symm d,λ k,(cov k).swap,_⟩, intro f, rw [e], simp [d,add_comm] }
end

lemma fixed_two {M t P Q u : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ P) (hq : 0 ≤ Q)
   (eq : P+Q=M-t) (default : u=P ∨ u=Q) :
   M^2*P-(M+t)*(P^2+Q^2)-t^2*u ≤ 4/27 * M^3 :=
begin
  have E : M=P+Q+t := by linarith only [eq],
  subst M,
  have hM := add_nonneg (add_nonneg hp hq) ht,
  rcases le_total P Q with ord|ord,
  { have best : P ≤ u := default.elim (λ e,e.ge) (λ e,e.symm ▸ ord),
    have A := mul_le_mul_of_nonneg_left best (sq_nonneg t),
    have B := mul_nonneg (mul_nonneg (add_nonneg hM ht) hq) (sub_nonneg.mpr ord),
    linarith only [A,B,pow_nonneg hM 3] },
  have best : Q ≤ u := default.elim (λ e,e.symm ▸ ord) (λ e,e.ge),
  have A := mul_le_mul_of_nonneg_left best (sq_nonneg t),
  have hz := sub_nonneg.mpr ord,
  rcases le_total t (P-Q) with a|a,
  { have B := mul_nonneg (mul_nonneg hz ht) (sub_nonneg.mpr a),
    have C := mul_nonneg hM (sq_nonneg (P+Q+t-2*(P-Q))),
    linarith only [A,B,C,pow_nonneg hM 3] },
  { have B := mul_nonneg (mul_nonneg hz (add_nonneg hq hq))
        (show 0 ≤ t+(P+Q+t)-2*(P-Q),by linarith only [a,hq,ht]),
    have C := mul_nonneg (sq_nonneg (P+Q+t-3*(P-Q)))
        (show 0 ≤ 4*(P+Q+t)-3*(P-Q),by linarith only [hp,hq,ht]),
    linarith only [A,B,C] }
end

lemma fixed_upper (inj : function.injective T)
    (id : ∀ x,changes T x → identifying T x) (size : fintype.card H=2) :
    ∃ F, guarantee2 T F (4/27) :=
begin
  let d : H := classical.choice (by apply_instance : nonempty H),
  refine ⟨_,default_upper inj id d _⟩,
  intros M t w ht sm nn hm i,
  obtain ⟨j,ne,cov,eval⟩ := other size i,
  rw [eval w] at hm, rw [eval],
  exact fixed_two ht (nn i) (nn j) hm ((cov d).imp (congr_arg w) (congr_arg w))
end

end symbol

end agnostic
end ds_audit
