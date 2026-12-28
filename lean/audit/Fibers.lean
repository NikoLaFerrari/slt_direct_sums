/-
Partition a finite experiment into equally likely observations for each
fixed target. Individual fibers can have different sizes, and the mass
of a whole fiber may be zero. There is no conditioning on a null event.
-/
import .Optimal

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace fibers

variables {Z B H Y : Type} [fintype Z] [fintype B] [fintype Y]

def size (π : Z → B) (b : B) : ℕ := fintype.card {z // π z = b}

def mass (π : Z → B) (w : H → Z → ℝ) (h : H) (b : B) : ℝ :=
  ∑ z : {z // π z = b}, w h z

def mean (π : Z → B) (p : Z → Y → ℝ) (b : B) (y : Y) : ℝ :=
  (∑ z : {z // π z = b}, p z y) / size π b

variables {w : H → Z → ℝ} {f : H → Z → Y} {p : Z → Y → ℝ}
variables {π : Z → B} {s : B → Z}

structure uniform (π : Z → B) (s : B → Z) (w : H → Z → ℝ) (f : H → Z → Y) : Prop :=
(right : ∀ b, π (s b) = b)
(weight : ∀ h z, w h z = w h (s (π z)))
(label : ∀ h z, f h z = f h (s (π z)))

lemma size_pos (unif : uniform π s w f) (b : B) : 0 < size π b :=
  fintype.card_pos_iff.mpr ⟨⟨s b,unif.right b⟩⟩

lemma mass_law (π : Z → B) (hw : ∀ h, law (w h)) (h : H) : law (mass π w h) :=
begin
  split,
  { intro b, unfold mass, apply sum_nonneg,
    intros z hz, exact (hw h).1 (↑z) },
  { unfold mass,
    rw [fintype.sum_fiberwise π (w h), (hw h).2] }
end

lemma mass_eq (unif : uniform π s w f) (h : H) (b : B) :
  mass π w h b = (size π b : ℝ) * w h (s b) :=
begin
  have he : ∀ z : {z // π z = b}, w h z = w h (s b) :=
    λ z, by rw [unif.weight h z,show π (↑z) = b, from z.property],
  unfold mass size, simp_rw [he],
  rw [sum_const,card_univ,nsmul_eq_mul]
end

lemma reciprocal (π : Z → B) (w : H → Z → ℝ) (h : H) :
  ∑ b, mass π w h b / (size π b : ℝ) = ∑ z, w h z / (size π (π z) : ℝ) :=
begin
  rw [← fintype.sum_fiberwise π (λ z, w h z / (size π (π z) : ℝ))],
  refine sum_congr rfl (λ b _, _),
  unfold mass, rw [sum_div],
  exact sum_congr rfl (λ z _, by rw [show π (↑z) = b, from z.property])
end

lemma mean_law (unif : uniform π s w f) (hp : ∀ z, law (p z)) (b : B) :
  law (mean π p b) :=
begin
  refine ⟨λ y,div_nonneg (sum_nonneg (λ z _, (hp z).1 _)) (nat.cast_nonneg _),_⟩,
  have hs : (size π b : ℝ) ≠ 0 := (nat.cast_pos.mpr (size_pos unif b)).ne',
  unfold mean, rw [← sum_div,sum_comm],
  simp_rw [λ z, (hp z).2],
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one],
  exact div_self hs
end

lemma score_mean [fintype H] (unif : uniform π s w f) (p : Z → Y → ℝ) (h : H) :
  score (mass π w) (λ a b, f a (s b)) (mean π p) h = score w f p h :=
begin
  unfold score mean,
  rw [← fintype.sum_fiberwise π (λ z, w h z * p z (f h z))],
  refine sum_congr rfl (λ b _, _),
  have hs : (size π b : ℝ) ≠ 0 := (nat.cast_pos.mpr (size_pos unif b)).ne',
  rw [mass_eq unif, mul_comm (size π b : ℝ), mul_assoc, mul_div_cancel' _ hs, mul_sum],
  refine sum_congr rfl (λ z _, _),
  dsimp only,
  rw [unif.weight h z, unif.label h z, show π (↑z) = b, from z.property]
end

/-- Number each different observation in a fiber once, including ties in
    the underlying sample. Enumeration depends on the observation only. -/
lemma realize {K : B → ℕ} (hk : ∀ b, size π b = K b)
  (a : Π b, fin (K b) → Y) :
  ∃ A : Z → Y, ∀ b, mean π (λ z, point (A z)) b = guess (a b) :=
begin
  let e : Π b : B, {z // π z = b} ≃ fin (K b) :=
    λ b, fintype.equiv_of_card_eq ((hk b).trans (fintype.card_fin _).symm),
  let A : Z → Y := λ z, a (π z) (e (π z) ⟨z,rfl⟩),
  have evalA : ∀ b (z : {z // π z = b}), A z = a b (e b z),
  { rintro b ⟨z,rfl⟩, refl },
  refine ⟨A,λ b,funext (λ y,_)⟩,
  unfold mean guess,
  rw [hk b], congr' 1,
  simp_rw [evalA b],
  rw [(e b).sum_comp (λ u, point (a b u) y)],
  simp only [point,hits,eq_comm],
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, fintype.card_subtype]
end

end fibers
end ds_audit
