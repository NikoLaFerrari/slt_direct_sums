/-
Q3, turn a two-bit representation into an actual deterministic rule on all observations.
-/
import .AgnosticGame

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

open tab

def table (axis : X → Prop) (lo hi : X → Y) (c : bits) (x : X) :=
  if axis x then (if c.1 then hi x else lo x)
  else (if c.2 then hi x else lo x)

def tag (axis : X → Prop) (lo hi : X → Y) (z : X × Y) :=
  if lo z.1 = hi z.1 then (if lo z.1=z.2 then fixed else miss)
  else if lo z.1 = z.2 then (if axis z.1 then a else c)
  else if hi z.1 = z.2 then (if axis z.1 then b else d)
  else miss

lemma tag_correct (axis : X → Prop) (lo hi : X → Y) (c : bits) (z : X × Y) :
  reward (table axis lo hi c) z = points c (tag axis lo hi z) :=
begin
  rcases c with ⟨i,j⟩,
  rcases z with ⟨x,y⟩,
  by_cases e : lo x = hi x,
  { cases i; cases j; by_cases h : hi x=y; simp [reward,hit,table,points,tag,good_bit,e,h] },
  { by_cases l : lo x=y,
    { have r : hi x ≠ y := λ f, e (l.trans f.symm),
      cases i; cases j; by_cases h : axis x;
        simp [reward,hit,table,points,tag,good_bit,e,h,l,r,ne.symm r] },
    { cases i; cases j; by_cases h : axis x; by_cases r : hi x=y;
        simp [reward,hit,table,points,tag,good_bit,e,h,l,r] } }
end

def two_bit (T : H → X → Y) :=
  ∃ (axis : X → Prop) (lo hi : X → Y) (t : H → bits),
    (∀ i, T i = table axis lo hi (t i)) ∧
    ((∀ i,t i ≠ (tt,tt)) ∨
     (∀ x, lo x ≠ hi x ∧ ∀ y, lo x=y ∨ hi x=y))

lemma use_cycle (codes : two_bit T) :
  ∃ L, quarter T L :=
begin
  obtain ⟨axis,lo,hi,t,repr,ok⟩ := codes,
  let r := tag axis lo hi,
  let L : X × Y → X → Y := λ z, table axis lo hi (cy (r z)),
  use L,
  intros s p hp h,
  have hs : ∀ k, reward (table axis lo hi k) = λ z, points k (r z) :=
    λ k, funext (tag_correct axis lo hi k),
  rw [repr h,hs],
  have hl : ∀ z, reward (L z) = λ x, points (cy (r z)) (r x) := λ z,hs _,
  simp_rw [hl],
  apply game_bound s p hp,
  cases ok,
  { exact or.inl (ok h) },
  right,
  rintro ⟨x,y⟩, obtain ⟨e,he⟩ := ok x, rcases he y with l|l,
  { have hh : y ≠ hi x := λ f, e (l.trans f),
    by_cases v : axis x; simp [r,tag,e,l,v,hh] },
  { have h' : lo x ≠ y := λ f,e (f.trans l.symm),
    by_cases v : axis x; simp [r,tag,e,l,h',v] }
end
end agnostic
end ds_audit
