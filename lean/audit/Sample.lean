/-
Finite realizable learning model. N indexes training rows and I indexes
columns. An observation contains the ordered training inputs, test input,
and ordered training labels. H indexes the targets and may include duplicates.
-/
import .Shuffle
import data.fintype.prod
import data.quot

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace sample

abbreviation obs (N X Y : Type) := (N → X) × X × (N → Y)

variables {N X Y H : Type}

def move (σ : equiv.perm N) (z : obs N X Y) : obs N X Y :=
  (z.1 ∘ σ,z.2.1,z.2.2 ∘ σ)

def same (N X Y : Type) : setoid (obs N X Y) :=
{ r := λ z u, ∃ σ : equiv.perm N, move σ z = u,
  iseqv := begin
    refine ⟨_,_,_⟩,
    { rintro ⟨x,t,y⟩, exact ⟨equiv.refl N,rfl⟩ },
    { rintro z _ ⟨σ,rfl⟩, refine ⟨σ.symm,_⟩,
      ext; simp [move] },
    { rintro z _ _ ⟨σ,rfl⟩ ⟨τ,rfl⟩, exact ⟨τ.trans σ,rfl⟩ }
  end }

def cls : obs N X Y → quotient (same N X Y) := @quotient.mk _ (same N X Y)
def rep : quotient (same N X Y) → obs N X Y := @quotient.out _ (same N X Y)

lemma rep_right (b : quotient (same N X Y)) : cls (rep b) = b :=
  @quotient.out_eq _ (same N X Y) b

lemma same_iff (z u : obs N X Y) :
  cls z = cls u ↔ ∃ σ : equiv.perm N, move σ z = u :=
  ⟨@quotient.exact _ (same N X Y) z u,@quotient.sound _ (same N X Y) z u⟩

lemma same_rep (z : obs N X Y) :
  ∃ σ : equiv.perm N, move σ z = rep (cls z) :=
  (same_iff _ _).mp (rep_right _).symm

def test (T : H → X → Y) (h : H) (z : obs N X Y) := T h z.2.1

def labeled (T : H → X → Y) (h : H) (x : N → X) (t : X) : obs N X Y :=
  (x,t,T h ∘ x)

variables [fintype N] [fintype X] [fintype Y]

def iid (D : X → ℝ) (x : N → X) := ∏ i, D (x i)

def experiment (D : X → ℝ) (T : H → X → Y) (h : H) (z : obs N X Y) : ℝ :=
  if z.2.2 = T h ∘ z.1 then iid D z.1 * D z.2.1 else 0

def orders (x : N → X) : ℕ :=
  fintype.card {u : N → X // ∃ σ : equiv.perm N, x ∘ σ = u}

def kappa (N : Type) [fintype N] (D : X → ℝ) : ℝ :=
  ∑ x : N → X, iid D x / (orders x : ℝ)

variables {D : X → ℝ} {T : H → X → Y}

lemma iid_law (hD : law D) : law (iid D : (N → X) → ℝ) :=
  law.prod (λ i : N,hD)

lemma integrate (D : X → ℝ) (T : H → X → Y) (h : H) (g : obs N X Y → ℝ) :
  (∑ z, experiment D T h z * g z) =
  ∑ x : N → X, ∑ t : X, iid D x * D t * g (labeled T h x t) :=
begin
  rw [← univ_product_univ, sum_product],
  refine sum_congr rfl (λ x _, _),
  rw [← univ_product_univ, sum_product],
  refine sum_congr rfl (λ t _, _),
  rw [sum_eq_single (T h ∘ x)],
  { simp [experiment,labeled] },
  { intros y _ hy, simp [experiment,hy] },
  { simp }
end

lemma experiment_law (hD : law D) (T : H → X → Y) (h : H) :
  law (experiment D T h : obs N X Y → ℝ) :=
begin
  have hx : law (iid D : (N → X) → ℝ) := iid_law hD,
  split,
  { intro z, unfold experiment, split_ifs,
    { exact mul_nonneg (hx.1 _) (hD.1 _) },
    { exact le_rfl } },
  { have e := integrate D T h (λ _ : obs N X Y, (1:ℝ)),
    simp only [mul_one,← mul_sum,hD.2,hx.2] at e,
    exact e }
end

lemma weight_move (D : X → ℝ) (T : H → X → Y) (h : H) (z : obs N X Y)
  (σ : equiv.perm N) : experiment D T h (move σ z) = experiment D T h z :=
begin
  have hy : z.2.2 ∘ σ = T h ∘ z.1 ∘ σ ↔ z.2.2 = T h ∘ z.1,
  { split,
    { intro h₁, ext i, obtain ⟨a,rfl⟩ := σ.surjective i, have h₂ := congr_fun h₁ a, exact h₂ },
    { intro h₁, rw [h₁] } },
  have hx : iid D (z.1 ∘ σ) = iid D z.1 := equiv.prod_comp σ (λ i, D (z.1 i)),
  unfold experiment, dsimp only [move], rw [hx],
  by_cases hv : z.2.2 = T h ∘ z.1,
  { rw [if_pos hv,if_pos (hy.mpr hv)] },
  { rw [if_neg hv,if_neg (mt hy.mp hv)] }
end

lemma unif (D : X → ℝ) (T : H → X → Y) :
  fibers.uniform cls rep (experiment D T : H → obs N X Y → ℝ) (test T) :=
begin
  refine ⟨rep_right,λ h z,_,λ h z,_⟩,
  { obtain ⟨σ,he⟩ := same_rep z, rw [← he, weight_move] },
  { obtain ⟨σ,he⟩ := same_rep z, rw [← he], refl }
end

end sample
end ds_audit
