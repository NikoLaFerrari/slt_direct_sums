/-
A decoder predicts a relation on records. The width counts possible
records over each input, with no bound on the ambient alphabet.
-/
import .RecordLists
noncomputable theory
namespace ds
namespace records
open extend
local attribute [instance] classical.prop_decidable
variables {A X S : Type} {d w : ℕ}

def decoder (S A : Type) := S → list A → A → Prop
def bounds (f : A → X) (w : ℕ) (states : list S) (D : S → list A → A → Prop) :=
  ∀ c ∈ states,∀ m,width f w (D c m)
def serves (d : ℕ) (states : list S) (D : S → list A → A → Prop) (s : list A) :=
  ∃ (c : S) (m : list A),c ∈ states ∧ m.length ≤ d ∧ part m s ∧ ∀ a ∈ s,D c m a
def works (f : A → X) (R : list A → Prop) (d w : ℕ)
  (states : list S) (D : S → list A → A → Prop) :=
  bounds f w states D ∧ ∀ s,R s → serves d states D s

def compress (f : A → X) (R : list A → Prop) (d w : ℕ) :=
  ∃ (S : Type) (states : list S) (D : S → list A → A → Prop),works f R d w states D

def local_on (R : list A → Prop) (E : list A) := λ s, R s ∧ part s E

theorem compact {f : A → X} {R : list A → Prop} (states : list S)
  (h : ∀ E, ∃ D,works f (local_on R E) d w states D) :
  compress f R d w :=
begin
  cases classical.axiom_of_choice h with L hL,
  cases full_family A with P hP,
  let D := λ (c : S) (m : list A) (a : A),P (λ E,L E c m a),
  refine ⟨S,states,D,_,_⟩,
  { intros c hc m x s hs all,
    cases realize hP.1 [] s (λ a E,L E c m a) (λ a ha,(all a ha).2) with E he,
    exact (hL E).1 c hc m x s hs (λ a ha,⟨(all a ha).1,he.2 a ha⟩) },
  { intros s hs,
    let event := λ (p : S × list A) (E : list A),
        p.2.length ≤ d ∧ part p.2 s ∧ ∀ a ∈ s,L E p.1 p.2 a,
    have all : ∀ E,part s E → ∃ p,p ∈ grid states (words s d) ∧ event p E,
    { intros E sub,
      cases (hL E).2 s ⟨hs,sub⟩ with c hh, cases hh with m hm,
      exact ⟨(c,m),inside hm.1 (has_word hm.2.1 hm.2.2.1),hm.2⟩ },
    cases select hP.1 hP.2 _ _ event all with p hp,
    have valid : ∃ E,event p E,
    { have lone : ∀ q ∈ [event p],P q,
      { intros q e,cases e with e e,{subst q,exact hp.2},{cases e} },
      cases hP.1 [] [event p] lone with E he, exact ⟨E,he.2 _ (or.inl rfl)⟩ },
    cases valid with E he,
    refine ⟨p.1,p.2,(points hp.1).1,he.1,he.2.1,_⟩,
    intros a ha, by_contra hn,
    have neg := hP.2 _ hn,
    have both : ∀ q ∈ [event p,λ u,¬L u p.1 p.2 a],P q,
    { intros q hq,cases hq with e e,{subst q,exact hp.2},
      cases e with e e,{subst q,exact neg},{cases e} },
    cases hP.1 [] _ both with v hv,
    have yes : event p v := hv.2 _ (or.inl rfl),
    exact hv.2 _ (or.inr (or.inl rfl)) (yes.2.2 a ha) }
end

end records
end ds
