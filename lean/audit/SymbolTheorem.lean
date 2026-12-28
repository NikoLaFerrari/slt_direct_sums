/-
Q3, equality at the first two sample sizes across the two growth regimes. Each concept is indexed once. Input and label types may differ between the two experiments.
-/
import .SymbolClassify

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

open symbol
variables {K U V : Type}

/-- Across the two regimes, equality at sample sizes one and two is
equivalent to the structural description in Theorem 2 of Agnostic Powers.
For arbitrary (possibly uncountable) types, same_size permits any two
infinite indexing types. With countable labels each input identifying
the concept implies that an infinite class is countably infinite. -/
theorem first_two_agree (T : H → X → Y) (S : K → U → V) [nonempty H] [nonempty K]
    (inj : function.injective T) (inj' : function.injective S)
    (ns : ∃ x,changes T x) (all : ∀ x,identifying T x) (bad : ¬∀ z,identifying S z) :
    (equal_first_two T S ↔
       infinite Y ∧ tracks S ∧ several H ∧ several K ∧ same_size H K) ∧
    standard T ∧
    (tracks S → (several K → standard S) ∧
      (¬several K → duo.bounded S (4/27) (4/27))) :=
begin
  refine ⟨⟨_,_⟩,observe_symbol inj (λ x _,all x) ns (or.inr all),_⟩,
  { intro h, obtain ⟨inf,track,many,e⟩ := force inj inj' ns all bad h,
    have E : same_size K H,
    { rcases e with ⟨f,g,eq⟩|⟨i,j⟩,
      { exact or.inl ⟨g,f,eq.symm⟩ },
      { exact or.inr ⟨j,i⟩ } },
    exact ⟨inf,track,spread E many,many,e⟩ },
  { rintro ⟨inf,track,_,many,e⟩, exact suffice inj inj' ns all ⟨inf,track,many,e⟩ },
  { intro t, exact ⟨λ many,observe_symbol inj' t.1 t.2.2 (or.inl many),constant_two inj' t⟩ }
end

end agnostic
end ds_audit
