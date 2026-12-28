/-
The two opposed binary laws. A product estimate bounds the total mass
of mistakes without any square roots or limiting arguments.
-/
import .VoteTheorem

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {X I : Type} [fintype X] [fintype I]

lemma cross_mass {u v : X → ℝ} {a : ℝ} (hu : ∀ i,0 ≤ u i) (hv : ∀ i,0 ≤ v i)
    (ha : 0 ≤ a) (prod : ∀ i,u i*v i=a) :
    (len X)^2*a ≤ (∑ i,u i)*(∑ j,v j) :=
begin
  have E : (∑ i : X,∑ j : X,2*a) ≤ ∑ i : X,∑ j : X,(u i*v j+v i*u j),
  { refine sum_le_sum (λ i _,sum_le_sum (λ j _,pairwise ha
         (mul_nonneg (hu i) (hv j)) (mul_nonneg (hv i) (hu j)) _)),
    rw [mul_mul_mul_comm,prod i,mul_comm (v j),prod j,pow_two] },
  simp_rw [name_sum,sum_add_distrib,←mul_sum] at E,
  simp_rw [←sum_mul] at E,
  linarith only [E]
end

def wrong (F : X → bool) (p q : X → ℝ) (x : X) :=
   if F x=tt then q x else p x

lemma test_bound {p q : X → ℝ} (hp : law p) (hq : law q) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ x,p x*q x=a)
    (e : 3/4 ≤ (len X)^2*a) (F : X → bool) :
   1/2 ≤ ∑ x,wrong F p q x :=
begin
  have u : ∀ x,0 ≤ wrong F p q x :=
    by intro x; unfold wrong; split_ifs; [exact hq.1 x,exact hp.1 x],
  have v : ∀ x,0 ≤ wrong F q p x :=
    by intro x; unfold wrong; split_ifs; [exact hp.1 x,exact hq.1 x],
  have g : ∀ x, wrong F p q x*wrong F q p x=a :=
    by intro x; unfold wrong; split_ifs; [rw [mul_comm,h],rw [h]],
  have B := e.trans (cross_mass u v ha g),
  have S : (∑ x,wrong F p q x) + (∑ x,wrong F q p x) = 2,
  { have E : ∀ x,wrong F p q x+wrong F q p x=p x+q x :=
      by intro x; unfold wrong; split_ifs; [rw [add_comm],refl],
    rw [←sum_add_distrib], simp_rw [E],
    rw [sum_add_distrib,hp.2,hq.2], norm_num },
  generalize h1 : (∑ x,wrong F p q x)=s,
  generalize h2 : (∑ x,wrong F q p x)=r, rw [h1,h2] at B S,
  have er : r=2-s := by linarith only [S],
  rw [er] at B, linarith only [B,sq_nonneg (2*s-1)]
end

def coin (g : ℝ) (b c : bool) := if c=b then (1+g)/2 else (1-g)/2

lemma coin_law {g : ℝ} (lo : 0 ≤ g) (hi : g ≤ 1) (b : bool) : law (coin g b) :=
begin
  refine ⟨λ c,_,_⟩,
  { unfold coin, split_ifs; linarith },
  { rw [fintype.sum_bool], cases b; simp [coin]; ring }
end

lemma coin_loss [nonempty I] (g : ℝ) (b : bool) (F : (I → bool) → bool) (hp : law (coin g b)) :
   rule_cost (coin g b) b F =
     ∑ x, samples (coin g b) x * (if F x=b then 0 else g) :=
begin
  have h : law (samples (coin g b) : (I → bool) → ℝ) := sample_law hp,
  have e : ∀ x, (if F x=b then (0:ℝ) else g) = coin g b b-coin g b (F x) :=
    by intro x; unfold coin; split_ifs; try {contradiction}; ring,
  simp_rw [e],
  change _ = avg (samples (coin g b)) (λ x,coin g b b-coin g b (F x)),
  rw [avg_sub,avg_const h], refl
end

end mode

end agnostic
end ds_audit
