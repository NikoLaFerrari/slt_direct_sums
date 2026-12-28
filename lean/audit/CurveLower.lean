/-
Concentrating the law at one identifying input embeds every finite
subalphabet. An arbitrary prediction there may be decoded to a valid name.
-/
import .CurveGame

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve

open sparse
local attribute [-instance] fin.decidable_eq decidable_eq_of_subsingleton

variables {X Y H J : Type} [fintype J] [nonempty J]
variables {T : H → X → Y} {n : ℕ} [nonempty (fin n)] {L : ℝ} {p : J → ℝ}

def alphabet_bound (H : Type) (n : ℕ) [nonempty (fin n)] (L : ℝ) :=
  ∀ (A : Type) (f : fintype A), nonempty A → (A ↪ H) → @mode.cap_mode (fin n) A _ _ f L

lemma label_cost (x : X) {u : J → Y} (hu : function.injective u) (p : J → ℝ)
    (f : X → Y) {a : J} (e : f x = u a) :
   accuracy p (λ j,(x,u j)) f = p a :=
begin
  refine eq.trans (mode.avg_map _ (mode.spike a) (λ i,_)) (mode.point_weight p a),
  by_cases k : i=a,
  { subst i, simp [reward,hit,e,mode.spike] },
  { have d : f x ≠ u i := λ t,k (hu (t.symm.trans e)),
    simp [reward,hit,mode.spike,d,k] }
end

lemma label_lower (x : X) {u : J → Y} (hu : function.injective u) (hp : law p)
    (f : X → Y) :
   accuracy p (λ j,(x,u j)) f ≤ p (function.inv_fun u (f x)) :=
begin
  by_cases e : ∃ j,f x = u j,
  { obtain ⟨j,h⟩ := e,
    rw [label_cost x hu p f h,h,function.left_inverse_inv_fun hu j] },
  { have g : ∀ i,reward f (x,u i)=0 :=
      λ i,by simp [reward,hit,show f x ≠ u i,from λ t,e ⟨i,t⟩],
    unfold accuracy, simp_rw [g,avg_const hp], exact hp.1 _ }
end

theorem on_names (inj : function.injective T) {x : X} (hx : identifying T x)
    (g : feasible T n L) : alphabet_bound H n L :=
begin
  obtain ⟨F,hF⟩ := g,
  intros A f ne e, letI := f, letI := ne,
  let u := λ j : A,T (e j) x,
  have hu : function.injective u := λ i j h,e.injective (inj (hx _ _ h)),
  let z : A → X × Y := λ j,(x,u j),
  let G := λ y : fin n → A,function.inv_fun u (F (z ∘ y) x),
  apply mode.mode_minimax G,
  intros q hq a,
  have r := hF A f q z hq (e a),
  rw [label_cost x hu q (T (e a)) rfl] at r,
  have B : learned q z F ≤ avg (samples q) (λ y,q (G y)) :=
    avg_le (sample_law hq) (λ y,label_lower x hu hq (F (z ∘ y))),
  exact (sub_le_sub_left B _).trans r
end

end curve

end agnostic
end ds_audit
