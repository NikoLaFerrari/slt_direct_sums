/-
The comparison learner copies a sole valid observation and takes the default
if there are none. Otherwise it uses the mode of the uniformly filled word.
-/
import .VoteSolo

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I Z : Type} [fintype I] [nonempty I] [fintype Z] [nonempty Z]

def hybrid (x : I → option Z) (y : I → Z) : option Z :=
   if drop x=none ∨ alone x then drop x else some (modal (filled x y))

lemma hybrid_valid (x : I → option Z) (y : I → Z) : eligible x (hybrid x y) :=
begin
  unfold eligible hybrid, split_ifs with h,
  { refl },
  { simp [mt or.inl h] }
end

lemma hybrid_rename (π : equiv.perm Z) (x : I → option Z) (y : I → Z) :
  hybrid (turn π x) (π ∘ y) = option.map π (hybrid x y) :=
begin
  have E : drop (turn π x)=none ↔ drop x=none :=
    by rw [drop_rename π.injective]; cases drop x; simp,
  unfold hybrid, simp only [E,alone_turn],
  split_ifs,
  { exact drop_rename π.injective x },
  { rw [fill_perm,modal_rename π.injective], refl }
end

lemma hybrid_below {t : ℝ} {w : Z → ℝ} (h : law (marked t w))
    (d : ℝ) (I : Type) [fintype I] [nonempty I] :
   reward t d w (samples (flat Z)) (hybrid : (I → option Z) → (I → Z) → option Z) ≤ income I t d w :=
  @dominate I Z (I → Z) _ _ _ _ t w (h.1 none) (λ i,h.1 (some i)) d _
    (uniform_words I Z) (words I) (λ π,rfl) hybrid hybrid_rename hybrid_valid

def benefit (d : ℝ) (w : Z → ℝ) (x : I → option Z) :=
  avg (samples (flat Z)) (λ y,marked d w (hybrid x y)-w (modal (filled x y)))

lemma benefit_empty (d : ℝ) (w : Z → ℝ) (I : Type) [fintype I] [nonempty I] :
   benefit d w (empty_word I Z) = d-mean w :=
begin
  have h : ∀ y : I → Z, hybrid (empty_word I Z) y=none :=
    by intro y; simp [hybrid,(blank_iff (empty_word I Z)).mpr rfl],
  unfold benefit, simp_rw [h,with_none],
  rw [avg_sub,avg_const (uniform_words I Z)],
  exact congr_arg (λ z,d-z) (mode_moment I w)
end

lemma benefit_solo (d : ℝ) (w : Z → ℝ) (i : I) (a : Z) :
  benefit d w (solo i a) = avg (samples (flat Z))
    (λ x : I → Z,w a-w (modal (change_at i a x))) :=
begin
  have h : ∀ y : I → Z, hybrid (solo i a) y=some a :=
    λ y,(if_pos (or.inr (show alone (solo i a),from ⟨i,a,rfl⟩))).trans (drop_solo i a),
  unfold benefit, simp_rw [h,with_name,fill_solo]
end

lemma benefit_zero (d : ℝ) (w : Z → ℝ) {x : I → option Z}
    (hne : x ≠ empty_word I Z) (h : ¬alone x) : benefit d w x=0 :=
begin
  have g : ¬(drop x=none ∨ alone x) := not_or_distrib.mpr ⟨mt (blank_iff x).mp hne,h⟩,
  unfold benefit hybrid,
  simp only [if_neg g,with_name,sub_self,avg_const (uniform_words I Z)]
end

end mode

end agnostic
end ds_audit
