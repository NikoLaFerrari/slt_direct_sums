/-
For at least three observations, both regimes have exactly the feasible
bounds of the symbol game on finite subalphabets, including all infinite sizes.
-/
import .CurveLabels

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve

open sparse
variables {X Y H K U V : Type} [nonempty H] [nonempty K]
variables {T : H → X → Y} {S : K → U → V} {n : ℕ} [nonempty (fin n)] {L : ℝ}

lemma follow_bound (hn : 3≤n) (inj : function.injective T)
    (id : ∀ x,changes T x → identifying T x) (many : symbol.several H)
    (lim : alphabet_bound H n L) (b : H) :
    bound T (follow T n b) L :=
begin
  intros I f p z hp a, letI := f,
  obtain ⟨A,u,h3,e,i,j,r,ea,eb,enc⟩ :=
    finite_cover many a b (λ k,symbol.index T (z k)),
  letI := u, haveI : nonempty A := ⟨i⟩,
  have lab : codes e T z r := enc,
  have g : law (mode.marked (empty_mass p r) (named p r)) :=
    by rw [←name_law]; exact mode.induced_law hp r,
  rw [ea,eb,coded_excess inj id lab hp],
  exact mode.large_alphabet hn h3 (lim A u ⟨i⟩ e) g i j
end

lemma via_names (hn : 3≤n) (inj : function.injective T)
    (id : ∀ x,changes T x → identifying T x) (ns : ∃ x,changes T x)
    (many : symbol.several H) :
    feasible T n L ↔ alphabet_bound H n L :=
begin
  obtain ⟨x,g⟩ := ns, let b := classical.choice (by apply_instance : nonempty H),
  exact ⟨on_names inj (id x g),λ lim,⟨follow T n b,follow_bound hn inj id many lim b⟩⟩
end

theorem equal_later (inj : function.injective T) (inj' : function.injective S)
    (ns : ∃ x,changes T x) (all : ∀ x,identifying T x) (track : tracks S)
    (many : symbol.several H) (q : symbol.several K) (e : symbol.same_size H K)
    (n : ℕ) (hn : 3≤n) : feasible T n = feasible S n :=
begin
  haveI : nonempty (fin n) := ⟨⟨0,by omega⟩⟩,
  funext w, apply propext, rw [via_names hn inj (λ x _,all x) ns many,
      via_names hn inj' track.1 track.2.2 q],
  exact same_alphabets e
end

end curve

end agnostic
end ds_audit
