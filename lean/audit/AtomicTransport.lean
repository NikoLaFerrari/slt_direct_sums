/-
Transfer by an injective map from raw words to the observed arrays at a
fixed target. Invalid arrays carry zero weight, even for zero input masses.
-/
import .AtomicSample

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

variables {J X Z Y H : Type} [fintype J] {p : X → ℝ} {s : finset X}
variables {V R K : Type} [fintype V] [fintype R] [fintype K]

lemma finite_window (g : game J X Z Y H) (h : H) (hp : probability p)
    (hs : 0 < mass p s) (a : Z → Y → ℝ)
    (z : (J → ↥s) → R) (hz : function.injective z)
    (w : K → R → ℝ) (f : K → R → V) (k : K) (j : R → Z) (i : V → Y)
    (hw : ∀ x,w k (z x) = weight (condition p s) x)
    (hz' : ∀ r,w k r ≠ 0 → ∃ x,z x = r)
    (he : ∀ x : J → ↥s,g.seen h (λ m,(x m : ↥s).val) = j (z x))
    (hf : ∀ x : J → ↥s,g.right h (λ m,(x m : ↥s).val) = i (f k (z x))) :
    g.window p s a h =
       mass p s ^ fintype.card J * (1-score w f (λ z y,a (j z) (i y)) k) :=
begin
  rw [game.scale_window g hs], congr' 1,
  have hs' : probability (condition p s) :=
    (finite_prob _).mpr (conditional_law hp hs),
  have hu := ((finite_prob _).mp (word_prob hs' J)).2,
  let F : R → ℝ := λ r,w k r * a (j r) (i (f k r)),
  have eq : score w f (λ z y,a (j z) (i y)) k = ∑ x,F (z x),
  { change ∑ r,F r = _,
    rw [← sum_image (λ x _ y _,@hz x y)],
    symmetry, apply sum_subset (subset_univ _),
    intros r _ hr, have h0 : w k r = 0,
    { by_contra e, obtain ⟨x,rfl⟩ := hz' r e, exact hr (mem_image_of_mem z (mem_univ x)) },
    exact mul_eq_zero_of_left h0 _ },
  rw [eq,←hu,←sum_sub_distrib],
  refine sum_congr rfl (λ x _,_), dsimp only [F,game.error],
  rw [he x,hf x,hw x,mul_sub,mul_one]
end

end atomic
end ds_audit
