/-
Q3. Classification of exact equality across the two growth regimes, for
every positive sample size. Each function has one index. The experiment
uses all finite record laws with arbitrary real weights.
-/
import .CurveBridge
import .CurveValue

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve

open symbol
variables {X Y H K U V : Type} [nonempty H] [nonempty K]
variables {T : H → X → Y} {S : K → U → V}

def agree (T : H → X → Y) (S : K → U → V) (n : ℕ) :=
   ∃ v, risk T n v ∧ risk S n v

def whole (T : H → X → Y) (S : K → U → V) :=
   ∀ n : ℕ, 1≤n → agree T S n

lemma two_events (T : H → X → Y) (S : K → U → V) :
    (agree T S 1 ∧ agree T S 2) ↔ equal_first_two T S :=
begin
  unfold agree, rw [at_one,at_one,at_two,at_two],
  exact ⟨by rintro ⟨⟨a,p,q⟩,⟨b,r,s⟩⟩; exact ⟨a,b,p,q,r,s⟩,
    by rintro ⟨a,b,p,q,r,s⟩; exact ⟨⟨a,p,q⟩,⟨b,r,s⟩⟩⟩
end

lemma later_values (inj : function.injective T) (inj' : function.injective S)
    (ns : ∃ x,changes T x) (all : ∀ x,identifying T x) (bad : ¬∀ z,identifying S z)
    (pair : agree T S 1 ∧ agree T S 2) :
    ∀ n, 3≤n → feasible T n = feasible S n :=
begin
  obtain ⟨_,track,g,k,e⟩ :=
    (first_two_agree T S inj inj' ns all bad).1.mp ((two_events T S).mp pair),
  exact equal_later inj inj' ns all track g k e
end

lemma finish_curve (inj : function.injective T) (inj' : function.injective S)
    (ns : ∃ x,changes T x) (all : ∀ x,identifying T x) (bad : ¬∀ z,identifying S z)
    (pair : agree T S 1 ∧ agree T S 2) : whole T S :=
begin
  intros n hn, by_cases e : n=1, { rw [e], exact pair.1 },
  by_cases f : n=2, { rw [f], exact pair.2 },
  obtain ⟨v,hv⟩ := risk_exists T ns n,
  refine ⟨v,hv,_⟩, unfold risk at hv ⊢,
  rw [←later_values inj inj' ns all bad pair n (by omega)], exact hv
end

/-- All three conditions of Theorem 2. For n ≥ 3 even the achievable
guarantees coincide, and each consists precisely of the bounds valid in
the finite subalphabet mode experiments. -/
theorem classify (T : H → X → Y) (S : K → U → V)
    (inj : function.injective T) (inj' : function.injective S)
    (ns : ∃ x,changes T x) (all : ∀ x,identifying T x) (bad : ¬∀ z,identifying S z) :
    (whole T S ↔ agree T S 1 ∧ agree T S 2) ∧
    ((agree T S 1 ∧ agree T S 2) ↔
       infinite Y ∧ tracks S ∧ several H ∧ several K ∧ same_size H K) ∧
    (whole T S →
      risk T 1 (1/4) ∧ risk S 1 (1/4) ∧
      (∃ w,symbol_value H w ∧ risk T 2 w ∧ risk S 2 w) ∧
      ∀ n : ℕ,3≤n → feasible T n = feasible S n ∧
        ∀ h : nonempty (fin n), feasible T n = @alphabet_bound H n h) :=
begin
  have B := first_two_agree T S inj inj' ns all bad,
  have A : whole T S → agree T S 1 ∧ agree T S 2 :=
     λ h,⟨h 1 le_rfl,h 2 (by norm_num)⟩,
  refine ⟨⟨A,finish_curve inj inj' ns all bad⟩,(two_events T S).trans B.1,_⟩,
  intro h, have g := A h,
  have pair := (two_events T S).mp g,
  obtain ⟨_,_,many,_,_⟩ := B.1.mp pair,
  obtain ⟨v,w,p,q,r,s⟩ := pair,
  have vq := (start ns all bad p q).2.2, subst v,
  rw [at_one,at_one,at_two,at_two],
  refine ⟨p,q,⟨w,at_size B.2.1 r,r,s⟩,_⟩,
  intros n hn,
  refine ⟨later_values inj inj' ns all bad g n hn,_⟩,
  intro u, letI := u, funext L, apply propext,
  exact via_names hn inj (λ x _,all x) ns many
end

end curve

end agnostic
end ds_audit
