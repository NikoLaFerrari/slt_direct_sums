/-
Move h units of mass from one row to a fixed lottery. The one-coordinate
identity is exact, with no regularity assumption on the test function.
-/
import .TransferProduct

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

open function
variables {I Z : Type} [fintype Z] [fintype I] {p r : Z → ℝ} {x : Z} {h : ℝ}

def move (p r : Z → ℝ) (x : Z) (h : ℝ) (y : Z) := p y+h*(r y-if y=x then 1 else 0)

lemma move_avg (p r : Z → ℝ) (x : Z) (h : ℝ) (f : Z → ℝ) :
   avg (move p r x h) f = avg p f+h*(avg r f-f x) :=
begin
  have E : ∀ y,move p r x h y * f y =
      p y*f y + h*(r y*f y-if y=x then f y else 0),
  { intro y,by_cases b : y=x;simp [move,b];ring },
  unfold avg,simp_rw [E],
  rw [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_ite_eq',if_pos (mem_univ x)]
end

lemma move_law (hp : law p) (hr : law r) (lo : 0 ≤ h) (hi : h ≤ p x) :
    law (move p r x h) :=
begin
  split,
  { intro y,unfold move,by_cases b : y=x,
    { rw [if_pos b,b],linarith only [hi,mul_nonneg lo (hr.1 x)] },
    { rw [if_neg b,sub_zero],exact add_nonneg (hp.1 y) (mul_nonneg lo (hr.1 y)) } },
  { have E := move_avg p r x h (λ _,1),
    rw [avg_const hp,avg_const hr,sub_self,mul_zero,add_zero] at E,
    simpa [avg] using E }
end

def mix (p s : Z → ℝ) (J : finset I) (i : I) := if i∈J then s else p

lemma mix_law (hp : law p) (hr : law r) (J : finset I) :
    ∀ i,law (mix p r J i) :=
by intro i;unfold mix;split_ifs;assumption

def effect (r : Z → ℝ) (x : Z) (F : (I → Z) → ℝ) (i : I) (z : I → Z) :=
  avg r (λ a,F (update z i a))-F (update z i x)

lemma insert_move (hp : law p) (r : Z → ℝ) (x : Z) (h : ℝ) (F : (I → Z) → ℝ)
    {i : I} {J : finset I} (ne : i∉J) :
    avg (product (mix p (move p r x h) (insert i J))) F =
    avg (product (mix p (move p r x h) J)) F +
    h * avg (product (mix p (move p r x h) J)) (effect r x F i) :=
begin
  let s := move p r x h,let P := mix p s J,
  have k : P i=p := if_neg ne,
  have E : mix p s (insert i J) = update P i s,
  { funext j,by_cases b : j=i,
    { subst j,simp [mix] },
    { rw [update_noteq b],simp [P,mix,b] } },
  rw [E,←replace P _ i (by rwa [k])],
  simp_rw [move_avg,avg_add,avg_scale],
  have t := replace P p i (by rwa [k]) F,
  rw [show update P i p=P,by rw [←k,update_eq_self]] at t,
  rw [t],refl
end

end transfer
end ds_audit
