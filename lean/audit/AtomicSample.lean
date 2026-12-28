/-
Fixed-marginal experiments from the ordered inputs. The index none is the
test input. Each some i is a labeled training input. A joint learner sees
the entire array of observations before choosing the vector of actions.
-/
import .AtomicMatch

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

open sample
variables {N I H X Y : Type}

def task (N : Type) (T : H → X → Y) : game (option N) X (obs N X Y) Y H :=
⟨λ h x, labeled T h (λ i,x (some i)) (x none), λ h x,T h (x none)⟩

def tasks (N I : Type) (T : H → X → Y) :
    game (I × option N) X (I → obs N X Y) (I → Y) (I → H) :=
⟨λ h x i, (task N T).seen (h i) (λ j,x (i,j)),
 λ h x i, (task N T).right (h i) (λ j,x (i,j))⟩

def raw (z : obs N X Y) : option N → X
| none := z.2.1
| (some i) := z.1 i

lemma raw_left (T : H → X → Y) (h : H) (x : option N → X) :
    raw ((task N T).seen h x) = x :=
by funext j; cases j; refl

lemma one_seen (N : Type) (T : H → X → Y) (h : H) :
    function.injective ((task N T).seen h) :=
function.left_inverse.injective (raw_left T h)

lemma many_seen (N I : Type) (T : H → X → Y) (h : I → H) :
    function.injective ((tasks N I T).seen h) :=
begin
  intros x y he, funext p, rcases p with ⟨i,j⟩,
  have e : (task N T).seen (h i) (λ j,x (i,j)) = (task N T).seen (h i) (λ j,y (i,j)) :=
    congr_fun he i,
  have r := congr_fun (one_seen N T (h i) e) j, exact r
end

variables [fintype N] [fintype I] [fintype X] [fintype Y]

lemma one_mass (T : H → X → Y) (D : X → ℝ) (h : H) (x : option N → X) :
    experiment D T h ((task N T).seen h x) = weight D x :=
begin
  change experiment D T h (labeled T h (λ i,x (some i)) (x none)) = weight D x,
  simp only [experiment,labeled,if_true,iid,weight,fintype.prod_option],
  rw [if_pos rfl,mul_comm]
end

lemma many_mass (T : H → X → Y) (D : X → ℝ) (h : I → H) (x : I × option N → X) :
    independent (experiment D T) h ((tasks N I T).seen h x) = weight D x :=
begin
  change (∏ i,experiment D T (h i) ((task N T).seen (h i) (λ j,x (i,j)))) = _,
  simp_rw [one_mass], unfold weight,
  rw [← univ_product_univ,prod_product]
end

lemma one_range (T : H → X → Y) (D : X → ℝ) (h : H) (z : obs N X Y)
    (hz : experiment D T h z ≠ 0) : (task N T).seen h (raw z) = z :=
begin
  rcases z with ⟨x,t,y⟩, change (if y = T h ∘ x then iid D x * D t else 0) ≠ 0 at hz,
  by_cases g : y = T h ∘ x,
  { subst y, refl },
  { rw [if_neg g] at hz, exact (hz rfl).elim }
end

lemma many_range (T : H → X → Y) (D : X → ℝ) (h : I → H) (z : I → obs N X Y)
    (hz : independent (experiment D T) h z ≠ 0) :
    (tasks N I T).seen h (λ u,raw (z u.1) u.2) = z :=
begin
  unfold independent at hz, funext i,
  have k := prod_ne_zero_iff.mp hz i (mem_univ i),
  exact one_range T D (h i) (z i) k
end

end atomic
end ds_audit
