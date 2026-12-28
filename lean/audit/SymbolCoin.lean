/-
Two names with no constant input. At a repeated invalid record return its own label. The order of distinct records supplies a fair choice.
-/
import .SymbolTwo

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace symbol
open duo

variables [fintype H] {I R : Type} {s : list I} {q : I → ℝ} {z : I → X × Y}

def select (p u : R) : R :=
  classical.some (show ∃ r, r ∈ ({p,u}:set R),from ⟨p,by simp⟩)

lemma select_either (p u : R) : select p u = p ∨ select p u = u :=
by simpa only [set.mem_insert_iff,set.mem_singleton_iff] using
  (classical.some_spec (show ∃ r, r ∈ ({p,u}:set R), from ⟨p,by simp⟩))

lemma select_eq (p u : R) : select p u = select u p :=
begin
  have move : ∀ (a b : set R) (h : ∃ r,r ∈ a) (k : ∃ r,r ∈ b), a=b →
    classical.some h = classical.some k :=
    by intros a b h k e; subst b,
  unfold select, apply move, ext x, simp [or_comm]
end

def coin (T : H → X → Y) (i j : H) (p u : X × Y) : X → Y :=
  if p=u then λ _,p.2 else if select p u=p then T i else T j

lemma distinct_coin (T : H → X → Y) (i j : H) {p u : X × Y} (ne : p ≠ u)
  (reward : (X → Y) → ℝ) :
   reward (coin T i j p u) + reward (coin T i j u p) = reward (T i)+reward (T j) :=
begin
  unfold coin, rw [if_neg ne,if_neg (ne.symm),select_eq u p],
  rcases select_either p u with e|e; simp [e,ne,ne.symm,add_comm]
end

def improve (T : H → X → Y) (i j : H) : learner X Y :=
  λ p u,if index T p=none ∧ index T u=none then coin T i j p u else basic T i p u

def bill (s : list I) (q : I → ℝ) (z : I → X × Y) (p : X × Y) :=
  wt s q (λ k,if z k=p then 1 else 0)

def charge (T : H → X → Y) (s : list I) (q : I → ℝ) (z : I → X × Y) (S : ℝ)
  (p u : X × Y) :=
  if index T p=none ∧ u=p then S-2*bill s q z p else 0

def test (s : list I) (q : I → ℝ) (z : I → X × Y) (r : X → Y) :=
  wt s q (λ k,reward r (z k))

lemma repeated (hq : ∀ i,0 ≤ q i) (T : H → X → Y) (i j : H) (p : X × Y) :
   bill s q z p ≤ test s q z (coin T i j p p) :=
begin
  refine wt_le _ hq (λ k,_),
  by_cases e : z k=p,
  { simp [coin,reward,hit,e] },
  { rw [if_neg e], exact nat.cast_nonneg _ }
end

lemma two_orders (hq : ∀ i,0 ≤ q i) (T : H → X → Y) (i j : H)
    (S : ℝ) (win : test s q z (T i) + test s q z (T j)=S) (p u : X × Y) :
  test s q z (basic T i p u) + test s q z (basic T j u p) ≤
  test s q z (improve T i j p u) + test s q z (improve T i j u p) +
    charge T s q z S p u :=
begin
  by_cases e : p=u,
  { subst u, cases m : index T p with a,
    { simp [basic,improve,charge,m,use_first],
      have rep : bill s q z p ≤ test s q z (coin T i j p p) := repeated hq T i j p,
      linarith only [win,rep] },
    { simp [basic,improve,charge,m,use_first] } },
  cases a : index T p with x; cases b : index T u with y;
    simp [basic,improve,charge,e,ne.symm e,a,b,use_first],
  rw [distinct_coin T i j e]
end

end symbol

end agnostic
end ds_audit
