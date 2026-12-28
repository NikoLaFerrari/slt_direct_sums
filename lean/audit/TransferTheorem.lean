/-
Q2. The finite perturbation, sign-change and external mass bounds used
in the equality and stability proofs for the three-label construction.
-/
import .TransferMixture

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

open function
variables {I Z H : Type} [fintype Z] [fintype I] [fintype H] [nonempty H]
variables {T : H → Z → ℝ} {p r : Z → ℝ} {x : Z} {h b a : ℝ} {z : I → Z} {s : bool}

def penalized (I : Type) [fintype I] (T : H → Z → ℝ) (p : Z → ℝ) (A : Z → Prop) (k : ℝ) :=
   ∀ v : Z → ℝ,law v → avg v (flag A) ≤ avg p (flag A) →
     experiment I T v + k*avg v (flag A) ≤ experiment I T p + k*avg p (flag A)

lemma allowed (hp : law p) (hr : law r) {A : Z → Prop} (e : A x)
    (out : avg r (flag A)=0) {k : ℝ} (opt : penalized I T p A k)
    (h : ℝ) (lo : 0 ≤ h) (hi : h ≤ p x) :
    experiment I T (move p r x h) ≤ experiment I T p+h*k :=
begin
  have E := move_avg p r x h (flag A),
  rw [out,show flag A x=1,from if_pos e] at E,
  have g := opt _ (move_law hp hr lo hi) (by linarith only [E,lo]),
  rw [E] at g,linarith only [g]
end

/-- All sample positions are i.i.d. The maximizing column and sign may
depend on the whole sample. There are no assumptions on ties or on the
size of a positive external atom. The bounds on external mass and the
two witness inequalities are finite statements for every sample size. -/
theorem tests (I : Type) [fintype I] (T : H → Z → ℝ) (p : Z → ℝ)
    (bt : bounded T) (hp : law p) :
    (∀ (r : Z → ℝ) (x : Z) (b a : ℝ), law r → balanced T r x b a →
      ((∃ S : (I → Z) → bool,∀ z,wins T p z (S z)) ∧
       (∃ R : I → (I → Z) → bool,∀ i z,wins T p (update z i x) (R i z))) ∧
      (∀ (S : (I → Z) → bool), (∀ z,wins T p z (S z)) →
        (∀ h : ℝ,0 ≤ h → h ≤ p x →
         experiment I T p + h*improvement T p r x b a S - (3*(len I)^2-len I)*h^2 ≤
            experiment I T (move p r x h)) ∧
        (∀ R : I → (I → Z) → bool, (∀ i z,wins T p (update z i x) (R i z)) →
            guaranteed T p r b a R ≤ improvement T p r x b a S) ∧
        (∀ (A : Z → Prop) (k : ℝ), A x → 0 < p x → avg r (flag A)=0 → penalized I T p A k →
           improvement T p r x b a S ≤ k)) ∧
      (∀ (i : I) (z : I → Z) (s : bool), 0 ≤ bonus T p r a i z s ∧
        ∀ j : H, top T p i z s = sign s * partial_score T p i z j →
          ∀ (k : H) (v : Z),r v * max 0
            (sign s*(T k v-T j v)-(top T p i z s-sign s*partial_score T p i z k))
             ≤ bonus T p r a i z s)) ∧
    (∀ A G : Z → Prop,joint T A G → 2 ≤ len I → avg p (flag A) ≤ 1/2 →
      (len I*avg p (flag A))^2/(64*(1+len I*avg p (flag A))) ≤ len I-experiment I T p) ∧
    (∀ (A : Z → Prop) (l : ℝ),choices T A → 0 ≤ l → (∀ u,¬A u → p u ≤ l) →
      len I-experiment I T p ≤ (len I)^2*(l+(avg p (flag A))^2)) ∧
    (∀ (x : Z) (q : ℝ),0 ≤ q → q ≤ 1 →
      law (mixture p x q) ∧ (1-q)*experiment I T p ≤ experiment I T (mixture p x q)) :=
begin
  refine ⟨_,λ A G g n small,external_loss hp bt g n small,
    λ A l tr hl sm,sparse_example hp tr hl sm I,
    λ x q pos hi,⟨mixture_law hp x pos hi,thinning hp T x pos hi I⟩⟩,
  intros r x b a hr u,refine ⟨selections T p x I,_,_⟩,
  { intros S w,
    exact ⟨λ h l z,shift_bound hp hr bt u w l z,
      λ R v,estimate hp hr bt u w v,
      λ A k e pos out opt,optimizer hp hr bt u w pos (allowed hp hr e out opt)⟩ },
  { exact λ i z s,⟨nonnegative hr u p i z s,λ j m k v,rival hr u m k v⟩ }
end

end transfer
end ds_audit
