/-
Pushforwards of finite laws on records and on i.i.d. words.
-/
import .VotePrior

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I X Y Z : Type} [fintype I] [fintype X] [fintype Y] [fintype Z]

def spike (a b : Z) : ℝ := if b=a then 1 else 0

lemma point_weight (p : Z → ℝ) (a : Z) : avg p (spike a) = p a :=
by simp [avg,spike]

lemma point_test (x : Z) (f : Z → ℝ) :
   (∑ a, spike a x * f a) = f x :=
by simp [spike]

lemma spikes (x a : I → Z) :
   spike a x = ∏ i,spike (a i) (x i) :=
begin
  by_cases e : x=a,
  { subst x, simp [spike] },
  { obtain ⟨i,hi⟩ := not_forall.mp (mt funext e),
    rw [prod_eq_zero (mem_univ i) (show spike (a i) (x i)=0,by simp [spike,hi])],
    simp [spike,e] }
end

def induced (p : X → ℝ) (g : X → Z) : Z → ℝ :=
  λ a,avg p (λ x,spike a (g x))

lemma convert_mean (p : X → ℝ) (g : X → Z) (f : Z → ℝ) :
  avg p (λ x,f (g x)) = avg (induced p g) f :=
begin
  change _ = ∑ a,avg p (λ x,spike a (g x))*f a,
  simp_rw [←avg_shift],
  rw [←avg_sum (λ a x,spike a (g x)*f a)],
  simp_rw [point_test]
end

lemma induced_law {p : X → ℝ} (hp : law p) (g : X → Z) : law (induced p g) :=
begin
  refine ⟨λ z,sum_nonneg (λ x _, mul_nonneg (hp.1 x) _),_⟩,
  { unfold spike, split_ifs; norm_num },
  { have E := convert_mean p g (λ _,1), dsimp only at E, rw [avg_const hp] at E,
    simpa [avg] using E.symm }
end

lemma prod_average (p : X → ℝ) (f : I → X → ℝ) :
   avg (samples p) (λ x : I → X,∏ i,f i (x i)) = ∏ i,avg p (f i) :=
  separate_mul (λ (_ : I),p) f

lemma translate (p : X → ℝ) (g : X → Z) (f : (I → Z) → ℝ) :
   avg (samples p) (λ x : I → X, f (g ∘ x)) = avg (samples (induced p g)) f :=
begin
  rw [convert_mean (samples p) (λ x : I → X,g ∘ x)],
  suffices E : induced (samples p) (λ x : I → X,g ∘ x) = samples (induced p g),
  { rw [E] },
  funext a, unfold induced, simp_rw [spikes],
  exact prod_average p (λ i b,spike (a i) (g b))
end

def combined (p : X → ℝ) (q : Y → ℝ) (g : X → Y → Z) : Z → ℝ :=
  λ a,avg p (λ x,avg q (λ y,spike a (g x y)))

lemma combined_mean (p : X → ℝ) (q : Y → ℝ) (g : X → Y → Z) (f : Z → ℝ) :
   avg p (λ x,avg q (λ y,f (g x y))) = avg (combined p q g) f :=
begin
  change _ = ∑ a,avg p (λ x,avg q (λ y,spike a (g x y)))*f a,
  simp_rw [←avg_shift],
  rw [←avg_sum (λ a x,avg q (λ y,spike a (g x y)*f a))],
  refine avg_map _ _ (λ x,_),
  rw [←avg_sum (λ a y,spike a (g x y)*f a)],
  simp_rw [point_test]
end

lemma combined_samples (p : X → ℝ) (q : Y → ℝ) (g : X → Y → Z) (f : (I → Z) → ℝ) :
    avg (samples p) (λ x : I → X,avg (samples q) (λ y : I → Y,
      f (λ i,g (x i) (y i)))) = avg (samples (combined p q g)) f :=
begin
  let G := λ (x : I → X) (y : I → Y) i,g (x i) (y i),
  rw [combined_mean (samples p) (samples q) G f],
  suffices E : combined (samples p) (samples q) G = samples (combined p q g),
  { rw [E] },
  funext a,
  have H : ∀ x : I → X, avg (samples q) (λ y : I → Y,spike a (G x y)) =
     ∏ i,avg q (λ y,spike (a i) (g (x i) y)),
  { intro x, simp_rw [spikes], exact prod_average q (λ i b,spike (a i) (g (x i) b)) },
  unfold combined,
  simp_rw [H],
  exact prod_average p (λ i x, avg q (λ y,spike (a i) (g x y)))
end

end mode

end agnostic
end ds_audit
