/-
Aggregate records into names and blanks. For a learner following a named
concept the constant inputs have the same accuracy as the comparator.
-/
import .CurveFinite

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve

open sparse
local attribute [-instance] fin.decidable_eq decidable_eq_of_subsingleton
variables {X Y H J I : Type} [fintype I] [fintype J] {T : H → X → Y}
variables {n : ℕ} [nonempty (fin n)] {p : I → ℝ} {e : J ↪ H}
variables {r : I → option J} {z : I → X × Y}

def select_name (b : H) (u : fin n → option H) : H := (mode.drop u).elim b id

def follow (T : H → X → Y) (n : ℕ) [nonempty (fin n)] (b : H) : rule X Y n :=
  λ u,T (select_name b (λ i,symbol.index T (u i)))

def codes (e : J ↪ H) (T : H → X → Y) (z : I → X × Y) (r : I → option J) :=
   ∀ i,symbol.index T (z i)=option.map e (r i)

lemma select_lift (e : J ↪ H) (b : J) (u : fin n → option J) :
   select_name (e b) (mode.turn e u) = e (select_name b u) :=
by unfold select_name; rw [mode.drop_rename e.injective]; cases mode.drop u; refl

lemma follow_lift (enc : codes e T z r) (b : J) (x : fin n → I) :
   follow T n (e b) (z ∘ x) = T (e (select_name b (r ∘ x))) :=
begin
  have E : (λ i,symbol.index T ((z ∘ x) i)) = mode.turn e (r ∘ x) :=
    funext (λ i,enc (x i)),
  unfold follow, rw [E,select_lift]
end

def named (p : I → ℝ) (r : I → option J) (a : J) := mode.induced p r (some a)
def empty_mass (p : I → ℝ) (r : I → option J) := mode.induced p r none

lemma name_law (p : I → ℝ) (r : I → option J) :
    mode.induced p r = mode.marked (empty_mass p r) (named p r) :=
by funext j; cases j; refl

def background (T : H → X → Y) (p : I → ℝ) (z : I → X × Y) (h : H) :=
   avg p (λ i,const_hit T h (z i))

lemma coded_accuracy (inj : function.injective T) (id : ∀ x,changes T x → identifying T x)
    (enc : codes e T z r) (p : I → ℝ) (h : H) (a : J) :
    accuracy p z (T (e a)) = background T p z h+named p r a :=
begin
  unfold accuracy, simp_rw [symbol.reward_code inj id h (e a),avg_add],
  refine congr_arg (λ u,background T p z h+u) _,
  unfold named mode.induced,
  apply mode.avg_map, intro i,
  rw [enc i], cases r i; simp [mode.spike,e.injective.eq_iff]
end

lemma name_mean (p : I → ℝ) (r : I → option J) (b : J) :
    avg (samples p) (λ x : fin n → I,named p r (select_name b (r ∘ x))) =
       mode.income (fin n) (empty_mass p r) (named p r b) (named p r) :=
begin
  rw [mode.translate p r (λ u : fin n → option J,named p r (select_name b u)),name_law],
  apply mode.avg_map, intro x,
  dsimp only [select_name], cases mode.drop x; refl
end

lemma coded_excess [nonempty J] (inj : function.injective T)
    (id : ∀ x,changes T x → identifying T x) (enc : codes e T z r) (hp : law p) (a b : J) :
    accuracy p z (T (e a))-learned p z (follow T n (e b)) =
       mode.regret n (empty_mass p r) (named p r b) (named p r) a :=
begin
  have h : law (samples p : (fin n → I) → ℝ) := sample_law hp,
  unfold learned, simp_rw [follow_lift enc,coded_accuracy inj id enc p (e b)],
  rw [avg_add,avg_const h,name_mean,add_sub_add_left_eq_sub], refl
end

end curve

end agnostic
end ds_audit
