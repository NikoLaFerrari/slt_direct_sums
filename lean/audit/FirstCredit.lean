/-
Q2, first observation. Dual bounds for a finite row law.
R z u says that u agrees at the column selected by z.
-/
import .UniformOne

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace one
open uniform

variables {Z J : Type} [fintype Z] [fintype J]
variables {p : Z → ℝ} {U V : Z → Prop} {R : Z → Z → Prop} {t : ℝ}

def wt (p : Z → ℝ) (U : Z → Prop) : ℝ := ∑ z, if U z then p z else 0
def agree (F : Z → J → Prop) (s : Z → J) (z u : Z) := F u (s z) ↔ F z (s z)
def credit (p : Z → ℝ) (R : Z → Z → Prop) (t : ℝ) (z : Z) :=
  p z*(2*t - wt p (R z))

lemma wt_nonneg (hp : ∀ z,0 ≤ p z) (U : Z → Prop) : 0 ≤ wt p U :=
sum_nonneg (λ z _,by { split_ifs,exact hp z,exact le_rfl })

lemma wt_mono (hp : ∀ z,0 ≤ p z) (h : ∀ z,U z → V z) : wt p U ≤ wt p V :=
begin
  refine sum_le_sum (λ z _,_),
  by_cases a : U z,
  { simp [a,h z a] },
  { simp [a],split_ifs,exact hp z,exact le_rfl }
end

lemma full (hp : law p) : wt p (λ z,true)=1 := by simpa [wt] using hp.2

lemma split (p : Z → ℝ) (U V : Z → Prop) :
    wt p U = wt p (λ z,U z ∧ V z) + wt p (λ z,U z ∧ ¬V z) :=
begin
  unfold wt,rw [← sum_add_distrib],refine sum_congr rfl (λ z _,_),
  by_cases a : V z;simp [a]
end

lemma split_all (p : Z → ℝ) (V : Z → Prop) :
    wt p (λ _,true) = wt p V + wt p (λ z,¬V z) :=
by simpa only [true_and] using split p (λ _,true) V

lemma fibers (p : Z → ℝ) (U : Z → Prop) (f : Z → J) :
    wt p U = ∑ j,wt p (λ z,U z ∧ f z=j) :=
begin
  unfold wt,rw [sum_comm],
  refine sum_congr rfl (λ z _,_),
  rw [sum_eq_single (f z)],
  { simp },
  { intros j _ h,simp [ne.symm h] },
  { simp }
end

lemma small (hp : ∀ z,0 ≤ p z) (U : Z → Prop) (R : Z → Z → Prop) (t : ℝ) :
    wt (credit p R t) U ≤ 2*t*wt p U :=
begin
  unfold wt,rw [mul_sum], refine sum_le_sum (λ z _,_),
  by_cases a : U z,
  { simp only [a,if_true,credit], linarith only [mul_nonneg (hp z) (wt_nonneg hp (R z))] },
  { simp [a] }
end

lemma expensive (hp : ∀ z,0 ≤ p z) (h : ∀ z,U z → 2*t ≤ wt p (R z)) :
    wt (credit p R t) U ≤ 0 :=
begin
  refine sum_nonpos (λ z _,_),split_ifs with a,
  { exact mul_nonpos_of_nonneg_of_nonpos (hp z) (sub_nonpos.mpr (h z a)) },
  { exact le_rfl }
end

lemma inbound_bound (hp : ∀ z,0 ≤ p z) (b : ℝ)
    (h : ∀ z,U z → b ≤ wt p (R z)) :
    wt (credit p R t) U ≤ wt p U * (2*t-b) :=
begin
  unfold wt, rw [sum_mul], refine sum_le_sum (λ z _,_),
  by_cases a : U z,
  { simp only [a,if_true,credit],
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (h z a) _) (hp z) },
  { simp [a] }
end

lemma clique (hp : ∀ z,0 ≤ p z) (h : ∀ z,U z → ∀ u,U u → R z u) :
    wt (credit p R t) U ≤ t^2 :=
begin
  refine (inbound_bound hp (wt p U) (λ z hz,wt_mono hp (h z hz))).trans _,
  linarith only [sq_nonneg (wt p U -t)]
end

lemma grouped (hp : ∀ z,0 ≤ p z) (f : Z → J)
    (h : ∀ z,U z → ∀ u,U u → f z=f u → R z u) :
    wt (credit p R t) U ≤ (fintype.card J:ℝ)*t^2 :=
begin
  rw [fibers _ U f],
  have e : (∑ j : J,t^2) = (fintype.card J:ℝ)*t^2 :=
    by rw [sum_const,card_univ,nsmul_eq_mul],
  rw [←e],
  exact sum_le_sum (λ j _,clique hp (λ z a u b,h z a.1 u b.1 (a.2.trans b.2.symm)))
end

end one
end ds_audit
