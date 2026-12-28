/-
Bridge the ordered product experiment to the division-free one- and two-sample
statements. All four translations preserve the same numerical guarantee.
-/
import .CurveSmall

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve

open sparse
variables {X Y H : Type} {T : H → X → Y} {L : ℝ}

lemma one_out {F : rule X Y 1} (h : bound T F L) : guarantee T (read_one F) L :=
begin
  intros s q hq a,
  rcases (show 0 ≤ mass s q,from wt_nn s hq (λ _,zero_le_one)).eq_or_lt with e|e,
  { simp [mass_empty s hq e.symm,e.symm] },
  obtain ⟨p,hp,E⟩ := normalize s hq e,
  have g := h _ _ p (entry s) hp a,
  rw [outcome_one hp] at g, unfold accuracy at g,
  have k := mul_le_mul_of_nonneg_left g (sq_nonneg (mass s q)),
  simp_rw [E],
  rw [avg_scale p (mass s q)],
  linarith only [k]
end

lemma two_out {F : rule X Y 2} (h : bound T F L) : duo.guarantee2 T (read_two F) L :=
begin
  intros J z s q hq a,
  rcases (show 0 ≤ mass s q,from wt_nn s hq (λ _,zero_le_one)).eq_or_lt with e|e,
  { simp [mass_empty s hq e.symm,e.symm] },
  obtain ⟨p,hp,E⟩ := normalize s hq e,
  have g := h _ _ p (z ∘ entry s) hp a,
  rw [outcome_two hp] at g, unfold accuracy at g, simp only [function.comp_apply] at g,
  have k := mul_le_mul_of_nonneg_left g (pow_nonneg e.le 3),
  simp_rw [E],
  simp_rw [avg_scale p (mass s q)],
  linarith only [k]
end

lemma one_in {G : X × Y → X → Y} (h : guarantee T G L) :
    bound T (pack_one G) L :=
begin
  intros I f p z hp a, letI := f,
  obtain ⟨s,q,hn,e,E⟩ := gather hp z,
  have g := h s q hn a,
  rw [e] at g, simp only [one_mul,one_pow,mul_one] at g,
  simp_rw [E] at g,
  rw [outcome_one hp,exact_one], exact g
end

lemma two_in {G : duo.learner X Y} (h : duo.guarantee2 T G L) :
    bound T (pack_two G) L :=
begin
  intros I f p z hp a, letI := f,
  have g := h I z univ.to_list p hp.1 a,
  rw [all_mass hp] at g, simp only [one_mul,one_pow,mul_one] at g,
  simp_rw [all_weights] at g,
  rw [outcome_two hp,exact_two], exact g
end

theorem at_one (T : H → X → Y) : risk T 1 = symbol.first_risk T :=
begin
  have E : feasible T 1 = (λ b,∃ G,guarantee T G b),
  { funext b, apply propext, exact
     ⟨by rintro ⟨F,h⟩; exact ⟨read_one F,one_out h⟩,
      by rintro ⟨G,h⟩; exact ⟨pack_one G,one_in h⟩⟩ },
  unfold risk symbol.first_risk, rw [E]
end

theorem at_two (T : H → X → Y) : risk T 2 = symbol.next_risk T :=
begin
  have E : feasible T 2 = (λ b,∃ G,duo.guarantee2 T G b),
  { funext b, apply propext, exact
     ⟨by rintro ⟨F,h⟩; exact ⟨read_two F,two_out h⟩,
      by rintro ⟨G,h⟩; exact ⟨pack_two G,two_in h⟩⟩ },
  unfold risk symbol.next_risk, rw [E]
end

end curve

end agnostic
end ds_audit
