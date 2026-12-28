/-
A sign change has cost at most twice the difference in row means.
Only one side of the window about zero contributes.
-/
import .TransferBonus

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

open function
variables {I Z H : Type} [fintype Z] [fintype I] [fintype H] [nonempty H]
variables {T : H → Z → ℝ} {p r : Z → ℝ} {x : Z} {h b a : ℝ} {z : I → Z} {s : bool}

variables {S : (I → Z) → bool} {R : I → (I → Z) → bool}

lemma restricted (bt : bounded T) (hr : law r) (u : balanced T r x b a) {i : I}
    (w : wins T p z (S z)) (v : wins T p (update z i x) s) :
    bonus T p r a i z s - 2*|b-a|*window (gap T p i z) ≤
      effect r x (score T p) i z + drift b a S z :=
begin
  have E := avg_le hr (dominates_after T p i z s),
  have F := switch bt w v (b-a),
  have G := common_after u v,
  unfold effect bonus drift,linarith only [E,F,G]
end

def guaranteed (T : H → Z → ℝ) (p r : Z → ℝ) (b a : ℝ) (R : I → (I → Z) → bool) :=
    ∑ i : I, avg (samples p) (λ z,
      bonus T p r a i z (R i z) - 2*|b-a|*window (gap T p i z))

lemma estimate (hp : law p) (hr : law r) (bt : bounded T) (u : balanced T r x b a)
    (w : ∀ z,wins T p z (S z))
    (v : ∀ i z,wins T p (update z i x) (R i z)) :
    guaranteed T p r b a R ≤ improvement T p r x b a S :=
sum_le_sum (λ i _, avg_le (sample_law hp) (λ z, restricted bt hr u (w z) (v i z)))

lemma selections (T : H → Z → ℝ) (p : Z → ℝ) (x : Z) (I : Type) [fintype I] :
    (∃ S : (I → Z) → bool,∀ z,wins T p z (S z)) ∧
    (∃ R : I → (I → Z) → bool,∀ i z,wins T p (update z i x) (R i z)) :=
begin
  obtain ⟨S,h⟩ := classical.axiom_of_choice (choose_sign T p : ∀ z : I → Z,∃ s,wins T p z s),
  exact ⟨⟨S,h⟩,λ i z,S (update z i x),λ i z,h _⟩
end

end transfer
end ds_audit
