/-
A response in one block may change two hands at the same tag. Keep track
of both hands when checking that the block still meets all conditions.
-/
import .HandMoves
noncomputable theory
namespace ds
local attribute [instance] classical.prop_decidable
namespace system
variables {I J : Type} {H : system I} {i : I} {b : bool} {p j k : J}
variables {A : J → Prop} {s : J}

abbreviation table (H : system I) (J : Type) := J → H.hand J

def tags (u : H.table J) (i : I) := λ j,((u j).c i).p
def slots (u : H.table J) (i : I) := λ j,((u j).c i).q

def responds (A : J → Prop) (s : J) (u : H.table J) (i : I) (b : bool) (p : J) :=
  ∃ v : H.table J, fair A s (tags v i) (slots v i) ∧
    (∀ j,v j = u j ∨ hand_step (u j) (v j) i b p) ∧
    ∃ j,A j ∧ hand_step (u j) (v j) i b p

lemma put_map {X Y : Type} (f : X → Y) (u : J → X) (j : J) (t : X) :
  (λ x,f (put u j t x)) = put (λ x,f (u x)) j (f t) :=
begin
  funext x, by_cases e : x = j, { subst x, rw [put_self,put_self] },
  { rw [put_ne _ _ e,put_ne _ _ e] }
end

lemma put_old {X : Type} (f : J → X) (j : J) : put f j (f j) = f :=
begin
  funext x, by_cases e : x = j, { subst x, rw put_self }, { rw put_ne _ _ e }
end

variables {u : H.table J}

lemma tags_put (u : H.table J) (j : J) (t : H.hand J) (i : I) :
  tags (put u j t) i = put (tags u i) j (t.c i).p :=
  put_map (λ a : H.hand J,(a.c i).p) u j t

lemma slots_put (u : H.table J) (j : J) (t : H.hand J) (i : I) :
  slots (put u j t) i = put (slots u i) j (t.c i).q :=
  put_map (λ a : H.hand J,(a.c i).q) u j t

lemma respond_one {t : H.hand J} (a : A j) (h : hand_step (u j) t i b p)
  (d : fair A s (put (tags u i) j (t.c i).p) (put (slots u i) j (t.c i).q)) :
  responds A s u i b p :=
begin
  refine ⟨put u j t,_,_,j,a,_⟩,
  { rw [tags_put,slots_put], exact d },
  { intro x, by_cases e : x = j,
    { subst x, rw put_self, exact or.inr h },
    { exact or.inl (put_ne _ _ e) } },
  { rw put_self, exact h }
end

lemma respond_two {t w : H.hand J} (h : fair A s (tags u i) (slots u i))
  (aj : A j) (ak : A k) (ne : j ≠ k)
  (x : hand_step (u j) t i ff p) (y : hand_step (u k) w i ff p)
  (tj : (t.c i).p = tags u i k) (wk : (w.c i).p = tags u i j)
  (qj : (t.c i).q = slots u i j) (qk : (w.c i).q = slots u i k) :
  responds A s u i ff p :=
begin
  refine ⟨put (put u j t) k w,_,_,k,ak,_⟩,
  { rw [tags_put,tags_put,slots_put,slots_put,tj,wk,qj,qk,put_old,put_old],
    exact h.swap aj ak ne },
  { intro z, by_cases a : z = k,
    { subst z, rw put_self, exact or.inr y },
    { rw put_ne _ _ a, by_cases e : z = j,
      { subst z, rw put_self, exact or.inr x },
      { exact or.inl (put_ne _ _ e) } } },
  { rw put_self, exact y }
end

end system
end ds

namespace ds
local attribute [instance] classical.prop_decidable
namespace system
variables {I J : Type} {H : system I} {i : I} {p j k : J}
variables {A : J → Prop} {s : J} {u : H.table J}

lemma add_tag (f : listed J) (h : fair A s (tags u i) (slots u i))
  (a : A p) (e : ¬∃ j,A j ∧ tags u i j = some p) :
  responds A s u i ff p :=
begin
  cases h.vacant_tag f a e with j hj,
  have no : ((u j).c i).p ≠ some p := by intro eq; have w := hj.2.symm.trans eq; cases w,
  have q := ((u j).ok i).2.2 hj.2,
  cases (u j).retag q (or.inl hj.2) (or.inr (rfl : some p = _)) no with t ht,
  apply respond_one hj.1 ht.1,
  have eq : (t.c i).q = slots u i j := ht.2.2,
  rw [ht.2.1,eq,put_old], apply h.tag_put _ _ _ e,
  intros y hy, rw ←option.some.inj hy, exact a
end

lemma drop_tag (h : fair A s (tags u i) (slots u i))
  (aj : A j) (pj : tags u i j = some p) (qj : slots u i j = none) :
  responds A s u i ff p :=
begin
  have sj : ((u j).c i).p ≠ none := by intro eq; have w := pj.symm.trans eq; cases w,
  cases (u j).retag qj (or.inr pj) (or.inl rfl) sj with t ht,
  by_cases blank : ∃ k,A k ∧ tags u i k = none,
  { cases blank with k hk,
    have ne : j ≠ k := λ eq,sj (eq.symm ▸ hk.2),
    have qk := ((u k).ok i).2.2 hk.2,
    have sk : ((u k).c i).p ≠ some p := by intro eq; have w := hk.2.symm.trans eq; cases w,
    cases (u k).retag qk (or.inl hk.2) (or.inr rfl) sk with w hw,
    exact respond_two h aj hk.1 ne ht.1 hw.1 (ht.2.1.trans hk.2.symm)
      (hw.2.1.trans pj.symm) ht.2.2 hw.2.2 },
  { apply respond_one aj ht.1,
    have eq : (t.c i).q = slots u i j := ht.2.2,
    rw [ht.2.1,eq,put_old], exact h.tag_put _ _ (λ x hy,by cases hy) blank }
end

lemma tag_response (r : H.R) (f : listed J) (h : fair A s (tags u i) (slots u i))
  (a : A p) : responds A s u i ff p :=
begin
  by_cases used : ∃ j,A j ∧ tags u i j = some p,
  { cases used with j hj, by_cases e : slots u i j = none,
    { exact drop_tag h hj.1 hj.2 e },
    { cases (u j).edge_move r hj.2 e with t ht, apply respond_one hj.1 ht.1,
      have ep : (t.c i).p = tags u i j := ht.2.1,
      have eq : (t.c i).q = slots u i j := ht.2.2,
      rw [ep,eq,put_old,put_old], exact h } },
  { exact add_tag f h a used }
end

lemma slot_response (f : listed J) (h : fair A s (tags u i) (slots u i))
  (as : A s) (a : A p) (ne : p ≠ s) : responds A s u i tt p :=
begin
  by_cases used : ∃ j,A j ∧ slots u i j = some p,
  { cases used with j hj,
    have u' : ((u j).c i).p ≠ none,
    { intro eq, have e := ((u j).ok i).2.2 eq, have w := hj.2.symm.trans e, cases w },
    cases (u j).slot_move u' (or.inr hj.2) with t ht, apply respond_one hj.1 ht.1,
    have ep : (t.c i).p = tags u i j := ht.2.1, rw [ep,put_old],
    cases ht.2.2 with e e,
    { rw e, exact h.slot_put _ _ (λ x hy,by cases hy) (λ x hy,by cases hy) },
    { rw [e,←hj.2,put_old], exact h } },
  { cases h.vacant_slot f as a ne used with j hj,
    cases (u j).slot_move hj.2.1 (show slots u i j = none ∨ slots u i j = some p,
      from or.inl hj.2.2) with t ht, apply respond_one hj.1 ht.1,
    have ep : (t.c i).p = tags u i j := ht.2.1, rw [ep,put_old],
    cases ht.2.2 with e e,
    { rw [e,←hj.2.2,put_old], exact h },
    { rw e, apply h.slot_put,
      { intros x hx, rw ←option.some.inj hx, exact ⟨a,ne⟩ },
      { intros x hx, rw ←option.some.inj hx, exact used } } }
end
end system
end ds
