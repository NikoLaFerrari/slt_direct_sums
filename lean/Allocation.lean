/-
Tags inject even when one participant leaves the whole block blank.
Slots inject only on their occupied values. These two conditions suffice
to find a participant for a move at any vacant position.
-/
import .BoardBound
noncomputable theory
namespace ds
local attribute [instance] classical.prop_decidable
variables {J : Type} {A : J → Prop} {s : J} {P Q : J → option J}

def unique_on (A : J → Prop) (f : J → option J) :=
  ∀ j k,A j → A k → f j = f k → j = k

structure fair (A : J → Prop) (s : J) (P Q : J → option J) : Prop :=
(tag_in : ∀ j p, A j → P j = some p → A p)
(slot_in : ∀ j p, A j → Q j = some p → A p ∧ p ≠ s)
(tags : unique_on A P)
(slots : ∀ j k p,A j → A k → Q j = some p → Q k = some p → j = k)

lemma finite_onto {B : Type} (h : listed B) (f : B → B) (inj : function.injective f) :
  function.surjective f :=
begin
  intro b, by_contra bad, cases h.size with n hn, cases hn with l hl,
  cases smaller_list (hl.2.1 b) with t ht,
  have le : l.length ≤ t.length,
  { apply hl.1.inject f (λ j _ k _ e,inj e), intros j hj,
    exact ht.2.1 _ (hl.2.1 _) (λ eq,bad ⟨j,eq⟩) },
  rw ←ht.1 at le, exact (nat.not_succ_le_self _) le
end

lemma full_image (h : listed J) (u : unique_on A P)
  (d : ∀ j, A j → ∃ p, A p ∧ P j = some p) (p : J) (ap : A p) :
  ∃ j, A j ∧ P j = some p :=
begin
  let B := {j // A j},
  let f : B → B := λ j,⟨classical.some (d j.val j.property),
                            (classical.some_spec (d j.val j.property)).1⟩,
  have e : ∀ j : B, P j.val = some (f j).val :=
    λ j,(classical.some_spec (d j.val j.property)).2,
  have inj : function.injective f,
  { intros a b eq, apply subtype.eq, apply u _ _ a.property b.property, rw [e a,e b,eq] },
  cases finite_onto (h.sub A) f inj ⟨p,ap⟩ with j hj,
  refine ⟨j.val,j.property,_⟩, rw [e j,hj]
end

namespace fair

lemma vacant_tag (h : fair A s P Q) (f : listed J) {p : J} (a : A p)
  (empty : ¬∃ j,A j ∧ P j = some p) : ∃ j,A j ∧ P j = none :=
begin
  by_contra no, apply empty, apply full_image f h.tags _ p a,
  intros j aj, cases e : P j with v,
  { exact false.elim (no ⟨j,aj,e⟩) },
  { exact ⟨v,h.tag_in j v aj e,rfl⟩ }
end

def padded (s : J) (q : option J) : option J :=
  if q = none then some s else q

lemma vacant_slot (h : fair A s P Q) (f : listed J) (as : A s)
  {q : J} (a : A q) (ne : q ≠ s) (empty : ¬∃ j,A j ∧ Q j = some q) :
  ∃ j,A j ∧ P j ≠ none ∧ Q j = none :=
begin
  by_contra no,
  have blank : ∀ j, A j → Q j = none → P j = none,
  { intros j aj e, by_contra b, exact no ⟨j,aj,b,e⟩ },
  let T := λ j,padded s (Q j),
  have u : unique_on A T,
  { intros j k aj ak eq, dsimp only [T,padded] at eq,
    cases e : Q j with v; cases t : Q k with w; simp [e,t] at eq,
    { exact h.tags j k aj ak ((blank j aj e).trans (blank k ak t).symm) },
    { exact false.elim ((h.slot_in k w ak t).2 eq.symm) },
    { exact false.elim ((h.slot_in j v aj e).2 eq) },
    { subst v, exact h.slots j k w aj ak e t } },
  have d : ∀ j, A j → ∃ p, A p ∧ T j = some p,
  { intros j aj, dsimp only [T,padded], cases e : Q j with v,
    { exact ⟨s,as,if_pos rfl⟩ },
    { exact ⟨v,(h.slot_in j v aj e).1,if_neg (by intro eq; cases eq)⟩ } },
  cases full_image f u d q a with j hj, cases hj with aj eq,
  dsimp only [T,padded] at eq, by_cases e : Q j = none,
  { rw if_pos e at eq, exact ne (option.some.inj eq.symm) },
  { rw if_neg e at eq, exact empty ⟨j,aj,eq⟩ }
end
end fair
end ds

namespace ds
local attribute [instance] classical.prop_decidable
namespace fair
variables {J : Type} {A : J → Prop} {s : J} {P Q : J → option J}

lemma tag_put (h : fair A s P Q) (j : J) (v : option J)
  (d : ∀ p, v = some p → A p) (e : ¬∃ k, A k ∧ P k = v) :
  fair A s (put P j v) Q :=
begin
  refine ⟨_,h.slot_in,_,h.slots⟩,
  { intros k p a eq, by_cases t : k = j,
    { subst k, rw put_self at eq, exact d p eq },
    { rw put_ne _ _ t at eq, exact h.tag_in k p a eq } },
  { intros k l ak al eq, by_cases a : k = j; by_cases b : l = j,
    { exact a.trans b.symm },
    { subst k, rw [put_self,put_ne _ _ b] at eq, exact false.elim (e ⟨l,al,eq.symm⟩) },
    { subst l, rw [put_ne _ _ a,put_self] at eq, exact false.elim (e ⟨k,ak,eq⟩) },
    { rw [put_ne _ _ a,put_ne _ _ b] at eq, exact h.tags _ _ ak al eq } }
end

lemma slot_put (h : fair A s P Q) (j : J) (v : option J)
  (d : ∀ p, v = some p → A p ∧ p ≠ s)
  (e : ∀ p, v = some p → ¬∃ k, A k ∧ Q k = some p) :
  fair A s P (put Q j v) :=
begin
  refine ⟨h.tag_in,_,h.tags,_⟩,
  { intros k p a eq, by_cases t : k = j,
    { subst k, rw put_self at eq, exact d p eq },
    { rw put_ne _ _ t at eq, exact h.slot_in k p a eq } },
  { intros k l p ak al ek el, by_cases a : k = j; by_cases b : l = j,
    { exact a.trans b.symm },
    { subst k, rw put_self at ek, rw put_ne _ _ b at el,
      exact false.elim (e p ek ⟨l,al,el⟩) },
    { subst l, rw put_self at el, rw put_ne _ _ a at ek,
      exact false.elim (e p el ⟨k,ak,ek⟩) },
    { rw put_ne _ _ a at ek, rw put_ne _ _ b at el, exact h.slots _ _ p ak al ek el } }
end

lemma swap (h : fair A s P Q) {j k : J} (aj : A j) (ak : A k) (ne : j ≠ k) :
  fair A s (put (put P j (P k)) k (P j)) Q :=
begin
  let f := put (put (λ x : J,x) j k) k j,
  have rj : f j = k := (put_ne _ _ ne).trans (put_self _ _ _),
  have rk : f k = j := put_self _ _ _,
  have rest : ∀ x, x ≠ j → x ≠ k → f x = x :=
    λ x u v, (put_ne _ _ v).trans (put_ne _ _ u),
  have af : ∀ x, A x → A (f x),
  { intros x ax, by_cases u : x = j, { subst x, rw rj, exact ak },
    by_cases v : x = k, { subst x, rw rk, exact aj }, rw rest x u v, exact ax },
  have twice : ∀ x,f (f x) = x,
  { intro x, by_cases u : x = j, { subst x, rw [rj,rk] },
    by_cases v : x = k, { subst x, rw [rk,rj] }, rw [rest x u v,rest x u v] },
  have eq : put (put P j (P k)) k (P j) = λ x,P (f x),
  { funext x, by_cases u : x = j, { subst x, rw [put_ne _ _ ne,put_self,rj] },
    by_cases v : x = k, { subst x, rw [put_self,rk] },
    rw [put_ne _ _ v,put_ne _ _ u,rest x u v] },
  rw eq, refine ⟨λ x p a,h.tag_in _ _ (af x a),h.slot_in,_,h.slots⟩,
  intros x y ax ay e, rw [←twice x,←twice y,h.tags _ _ (af x ax) (af y ay) e]
end

end fair
end ds
