/-
Realize the moves on one hand, holding all other cards fixed.
-/
import .CardMoves
noncomputable theory
namespace ds
local attribute [instance] classical.prop_decidable
namespace system
variables {I J : Type} {H : system I} {i : I} {b : bool} {j : J}

def hand_step (u v : H.hand J) (i : I) (b : bool) (j : J) :=
  v.z = u.z ∧ same_off i v.c u.c ∧ card.step (H.g i) (u.c i) (v.c i) b j

namespace hand
variables (u : H.hand J)

lemma edit {t : card J H.E H.V} (l : legal (H.g i) t)
  (d : H.fiber (λ k,(u.c k).e) u.z i t.e) (a : card.step (H.g i) (u.c i) t b j) :
  ∃ v : H.hand J, hand_step u v i b j ∧ v.c i = t :=
begin
  cases d with w hw,
  let c := put u.c i t,
  have eq : (λ k,(c k).e) = w,
  { funext k, by_cases e : k = i,
    { subst k, dsimp only [c], rw [put_self,hw.2.2] },
    { dsimp only [c], rw [put_ne _ _ e,hw.2.1 k e] } },
  have ok : ∀ k, legal (H.g k) (c k),
  { intro k, by_cases e : k = i,
    { subst k, dsimp only [c], rw put_self, exact l },
    { dsimp only [c], rw put_ne _ _ e, exact u.ok k } },
  let v : H.hand J := ⟨c,u.z,ok,eq.symm ▸ hw.1⟩,
  have at_i : v.c i = t := put_self _ _ _,
  refine ⟨v,⟨rfl,same_off.put _ _ _,_⟩,at_i⟩, rw at_i, exact a
end

lemma retag (q : (u.c i).q = none)
  (p : (u.c i).p = none ∨ (u.c i).p = some j) {v : option J}
  (d : v = none ∨ v = some j) (ne : (u.c i).p ≠ v) :
  ∃ t : H.hand J, hand_step u t i ff j ∧ (t.c i).p = v ∧ (t.c i).q = (u.c i).q :=
begin
  let a := u.c i,
  let c : card J H.E H.V := ⟨a.e,a.x,v,a.q⟩,
  have h := u.ok i,
  have l : legal (H.g i) c := ⟨h.1,h.2.1,λ _,q⟩,
  cases u.edit l (H.in_fiber u.mem i) (card.retag q p d ne) with t ht,
  refine ⟨t,ht.1,_,_⟩; rw ht.2; refl
end

lemma edge_move (r : H.R) (p : (u.c i).p = some j) (q : (u.c i).q ≠ none) :
  ∃ t : H.hand J, hand_step u t i ff j ∧ (t.c i).p = (u.c i).p ∧ (t.c i).q = (u.c i).q :=
begin
  let a := u.c i, have h := u.ok i,
  have ne : a.x ≠ (H.g i).root := λ e,q (h.2.1.2 e),
  cases (r _ _ u.mem i).2 _ (H.in_fiber u.mem i) _ h.1 ne with e he,
  let c : card J H.E H.V := ⟨e,a.x,a.p,a.q⟩,
  have l : legal (H.g i) c := ⟨he.2.2,h.2⟩,
  cases u.edit l he.1 (card.edge_step p he.2.1) with t ht,
  refine ⟨t,ht.1,_,_⟩; rw ht.2; refl
end

lemma slot_move (p : (u.c i).p ≠ none) (q : (u.c i).q = none ∨ (u.c i).q = some j) :
  ∃ t : H.hand J, hand_step u t i tt j ∧ (t.c i).p = (u.c i).p ∧
    ((t.c i).q = none ∨ (t.c i).q = some j) :=
begin
  cases card.endpoint (u.ok i) p q with c hc,
  have d : H.fiber (λ k,(u.c k).e) u.z i c.e :=
    ⟨_,u.mem,same_off.refl _ _,hc.2.1.symm⟩,
  cases u.edit hc.1 d hc.2.2.2.2 with t ht,
  refine ⟨t,ht.1,_,_⟩,
  { rw ht.2, exact hc.2.2.1 },
  { rw ht.2, exact hc.2.2.2.1 }
end

lemma hue_move (c : H.all_colors) :
  ∃ t : H.hand J, t.z ≠ u.z ∧ t.c = u.c :=
begin
  cases c _ _ u.mem with z hz, exact ⟨⟨u.c,z,u.ok,hz.1⟩,hz.2,rfl⟩
end

end hand
end system
end ds
