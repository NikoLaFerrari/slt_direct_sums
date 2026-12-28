/-
An empirical mode with a deterministic tie convention on sample positions.
The convention can use the order, never the spelling of a name.
A blank carries no vote.
-/
import .SampleMoments
import data.fintype.perm
import data.fintype.option
import data.fintype.prod

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse

variables {I Z Y : Type} [fintype I]

def votes (x : I → option Z) (j : Z) := (univ.filter (λ i, x i=some j)).card

def score (x : I → option Z) (i : I) := (x i).elim 0 (votes x)

def turn (f : Z → Y) (x : I → option Z) : I → option Y :=
  λ i,option.map f (x i)

lemma votes_rename {f : Z → Y} (hf : function.injective f) (x : I → option Z) (j : Z) :
    votes (turn f x) (f j) = votes x j :=
begin
  unfold votes, congr' 1, ext i, simp only [mem_filter,turn],
  cases x i; simp [hf.eq_iff]
end

lemma score_rename {f : Z → Y} (hf : function.injective f) (x : I → option Z) :
    score (turn f x) = score x :=
begin
  funext i, unfold score, rw [show turn f x i = option.map f (x i),from rfl],
  cases x i with z, { refl }, exact votes_rename hf x z
end

variables [nonempty I]

def select (k : I → ℕ) : I := classical.some (exists_mem_eq_sup' univ_nonempty k)

lemma selected (k : I → ℕ) (i : I) : k i ≤ k (select k) :=
  (le_sup' k (mem_univ i)).trans_eq (classical.some_spec
      (exists_mem_eq_sup' univ_nonempty k)).2

def drop (x : I → option Z) : option Z := x (select (score x))

def modal (x : I → Z) : Z := x (select (score (λ i,some (x i))))

lemma drop_full (x : I → Z) : drop (λ i,some (x i)) = some (modal x) := rfl

lemma drop_rename {f : Z → Y} (hf : function.injective f) (x : I → option Z) :
    drop (turn f x) = option.map f (drop x) :=
by unfold drop; rw [score_rename hf]; refl

lemma modal_rename {f : Z → Y} (hf : function.injective f) (x : I → Z) :
    modal (f ∘ x) = f (modal x) :=
  option.some.inj (drop_rename hf (λ i,some (x i)))

lemma scored {x : I → option Z} {j : Z} {i : I} (h : x i=some j) :
    score x i = votes x j := by unfold score; rw [h]; refl

lemma drop_count (x : I → option Z) (j : Z) : votes x j ≤ score x (select (score x)) :=
begin
  rcases (univ.filter (λ i,x i=some j)).eq_empty_or_nonempty with h|⟨i,hi⟩,
  { simp [votes,h] },
  { exact (scored (mem_filter.mp hi).2).symm.le.trans (selected _ i) }
end

lemma most {x : I → option Z} {a : Z} (h : drop x = some a) (j : Z) :
    votes x j ≤ votes x a := (drop_count x j).trans_eq (scored h)

lemma no_votes (x : I → option Z) : drop x=none ↔ ∀ i,x i=none :=
begin
  refine ⟨_,λ h,h _⟩,
  intros h i, cases e : x i with j, { refl },
  have hr : 0 < votes x j := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩,
  have hs : score x (select (score x)) = 0 := by
    unfold score; rw [show x (select (score x))=none, from h]; refl,
  exact false.elim (not_lt_of_ge (drop_count x j) (hs.symm ▸ hr))
end

end mode

end agnostic
end ds_audit
