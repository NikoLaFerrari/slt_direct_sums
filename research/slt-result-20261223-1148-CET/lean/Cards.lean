/-
One graph block of the many-factor construction. A card has an underlying
edge, one of its endpoints, and the optional tag and slot it occupies.
Unoccupied slots are represented by the root endpoint.
-/
import .Tensor
noncomputable theory
namespace ds
local attribute [instance] classical.prop_decidable
variables {I J E V : Type}

structure card (J E V : Type) :=
(e : E)
(x : V)
(p q : option J)

def legal (g : graph E V) (a : card J E V) :=
  g.hit a.e a.x ∧ (a.q = none ↔ a.x = g.root) ∧ (a.p = none → a.q = none)

abbreviation badge (J E V : Type) := (E × option J) ⊕ (option J × V)

namespace card
variables (a : card J E V) (g : graph E V)

def name : bool → option J
| ff := a.p
| tt := a.q

def code : bool → badge J E V
| ff := sum.inl (a.e, if g.hit a.e g.root then none else a.q)
| tt := sum.inr (a.p,a.x)

def show_at (b : bool) (j : J) : option (badge J E V) :=
  if a.name b = some j then some (a.code g b) else none

def value (j : J) := if a.q = some j then a.x else g.root

lemma here {b : bool} {j : J} (h : a.name b = some j) :
  a.show_at g b j = some (a.code g b) := if_pos h

lemma away {b : bool} {j : J} (h : a.name b ≠ some j) :
  a.show_at g b j = none := if_neg h

lemma nowhere {b : bool} (h : a.name b = none) (j : J) :
  a.show_at g b j = none :=
  a.away g (by rw h; intro he; cases he)

lemma presence {t : card J E V} {b : bool} {j : J}
  (eq : a.show_at g b j = t.show_at g b j) (h : a.name b = some j) :
  t.name b = some j ∧ a.code g b = t.code g b :=
begin
  rw a.here g h at eq,
  by_cases ht : t.name b = some j,
  { rw t.here g ht at eq, exact ⟨ht,option.some.inj eq⟩ },
  { rw t.away g ht at eq, cases eq }
end

lemma appeared {t : card J E V} {b : bool} {j : J}
  (ne : a.show_at g b j ≠ t.show_at g b j) :
  a.name b = some j ∨ t.name b = some j :=
begin
  by_cases h : a.name b = some j, { exact or.inl h },
  by_cases ht : t.name b = some j, { exact or.inr ht },
  exact false.elim (ne ((a.away g h).trans (t.away g ht).symm))
end

lemma tag_same {t : card J E V} {j : J} (ha : a.p = some j) (ht : t.p = some j)
  (eq : a.show_at g ff j = t.show_at g ff j) :
  a.e = t.e ∧ (¬g.hit a.e g.root → a.q = t.q) :=
begin
  have c := (a.presence g eq ha).2, rw [code,code] at c,
  have pr := sum.inl.inj c,
  have e := congr_arg prod.fst pr, change a.e = t.e at e, refine ⟨e,_⟩, intro nh,
  rw [←e,if_neg nh,if_neg nh] at pr, have u := congr_arg prod.snd pr, exact u
end

lemma slot_same {t : card J E V} {j : J} (ha : a.q = some j)
  (eq : a.show_at g tt j = t.show_at g tt j) :
  t.q = some j ∧ a.p = t.p ∧ a.x = t.x :=
begin
  cases a.presence g eq ha with h c, rw [code,code] at c,
  have pr := sum.inr.inj c, have u := congr_arg prod.fst pr, have v := congr_arg prod.snd pr,
  exact ⟨h,u,v⟩
end

lemma see_value {t : card J E V} {j : J}
  (eq : a.show_at g tt j = t.show_at g tt j) : a.value g j = t.value g j :=
begin
  unfold value, by_cases ha : a.q = some j,
  { have h := a.slot_same g ha eq, rw [if_pos ha,if_pos h.1,h.2.2] },
  { have ht : t.q ≠ some j := λ h,ha (t.slot_same g h eq.symm).1,
    rw [if_neg ha,if_neg ht] }
end

lemma root_test {j : J} (h : legal g a) (ha : a.q = some j) : a.x ≠ g.root :=
  λ e, by have t := h.2.1.2 e; rw ha at t; cases t

lemma same_value {t : card J E V} {j : J} (ha : legal g a) (ht : legal g t)
  (p : a.p = t.p) (eq : a.value g j = t.value g j) :
  a.show_at g tt j = t.show_at g tt j :=
begin
  unfold value at eq, unfold show_at, rw [name,name],
  by_cases u : a.q = some j; by_cases v : t.q = some j,
  { rw [if_pos u,if_pos v] at eq, rw [if_pos u,if_pos v,code,code,p,eq] },
  { rw [if_pos u,if_neg v] at eq, exact false.elim (a.root_test g ha u eq) },
  { rw [if_neg u,if_pos v] at eq, exact false.elim (t.root_test g ht v eq.symm) },
  { rw [if_neg u,if_neg v] }
end

def fits (p q : J) := a.p = some p ∧ (¬g.hit a.e g.root → a.q = some q)

lemma value_hit {p q : J} (l : legal g a) (ok : a.fits g p q) :
  g.hit a.e (a.value g q) :=
begin
  unfold value, by_cases e : a.q = some q,
  { rw if_pos e, exact l.1 },
  { rw if_neg e, by_contra h, exact e (ok.2 h) }
end

lemma same_tag {t : card J E V} {p q : J} (ha : a.fits g p q) (ht : t.fits g p q)
  (eq : a.e = t.e) : a.show_at g ff p = t.show_at g ff p :=
begin
  unfold show_at, rw [name,name,if_pos ha.1,if_pos ht.1,code,code,←eq],
  by_cases root : g.hit a.e g.root,
  { rw [if_pos root,if_pos root] },
  { rw [if_neg root,if_neg root,ha.2 root,ht.2 (eq ▸ root)] }
end

end card
end ds
