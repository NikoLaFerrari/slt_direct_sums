/-
What a pseudocube can retain from a many-factor board. An observed
tag and slot in one block necessarily encode an edge and an endpoint.
-/
import .Boards
noncomputable theory
namespace ds
open site
local attribute [instance] classical.prop_decidable
variables {D R I J : Type} {H : system I} {A : I → Prop}
variables {q : D → site I J} {r : R → H.hand J}

def study (H : system I) (A : I → Prop) (q : D → site I J) (r : R → H.hand J) :=
  cube ((H.board J A).trace q r)

def shows (q : D → site I J) (i : I) (b : bool) := ∃ j, used q (field i b j)
def both (q : D → site I J) (i : I) := shows q i ff ∧ shows q i tt

namespace study

lemma jump (h : study H A q r) {i : site I J} (u : used q i) (x : R) :
  ∃ y, H.read_hand A (r y) i ≠ H.read_hand A (r x) i ∧ 
       ∀ j, used q j → j ≠ i → H.read_hand A (r y) j = H.read_hand A (r x) j :=
  cube.at_input h u x

lemma not_fixed (h : study H A q r) : ¬used q site.fixed :=
begin
  intro u, cases h.2.1 with x, cases h.jump u x with y hy, exact hy.1 rfl
end

lemma real (h : study H A q r) {i : I} {b : bool} {j : J}
  (u : used q (field i b j)) : A i :=
begin
  by_contra ne, cases h.2.1 with x, cases h.jump u x with y hy, apply hy.1,
  rw [system.read_hand,system.read_hand,if_neg ne,if_neg ne]
end

lemma change (h : study H A q r) {i : I} {b : bool} {j : J}
  (u : used q (field i b j)) (x : R) :
  ∃ y, ((r y).c i).show_at (H.g i) b j ≠ ((r x).c i).show_at (H.g i) b j ∧
       (∀ k v w, used q (field k v w) → field k v w ≠ field i b j →
       ((r y).c k).show_at (H.g k) v w = ((r x).c k).show_at (H.g k) v w) ∧
       (used q site.color → (r y).z = (r x).z) :=
begin
  cases h.jump u x with y hy,
  exact ⟨y,λ e,hy.1 ((H.mark_eq (h.real u)).2 e),
    λ k v w hk ne,(H.mark_eq (h.real hk)).1 (hy.2 _ hk ne),
    λ hc,sum.inl.inj (hy.2 _ hc (by intro eq; cases eq))⟩
end

lemma unique (h : study H A q r) {i : I} {b : bool} {j k : J}
  (u : used q (field i b j)) (v : used q (field i b k)) : j = k :=
begin
  by_contra ne, cases h.2.1 with x,
  have no : ∀ t, ((r t).c i).name b ≠ some j,
  { intros t he, cases h.change v t with y hy,
    have eq := hy.2.1 _ _ _ u (by intro e; cases e; exact ne rfl),
    have ey := (((r t).c i).presence _ eq.symm he).1,
    cases card.appeared _ _ hy.1 with a a,
    { exact ne (option.some.inj (ey.symm.trans a)) },
    { exact ne (option.some.inj (he.symm.trans a)) } },
  cases h.change u x with y hy, cases card.appeared _ _ hy.1 with a a,
  { exact no y a }, { exact no x a }
end

lemma holder (h : study H A q r) {i : I} {p v : J} (u : used q (field i ff p))
  (w : used q (field i tt v)) (x : R) : ((r x).c i).p = some p :=
begin
  have when_filled : ∀ t, ((r t).c i).q = some v → ((r t).c i).p = some p,
  { intros t ht, cases h.change u t with y hy,
    have same := card.slot_same _ _ ht (hy.2.1 _ _ _ w (by intro e; cases e)).symm,
    cases card.appeared _ _ hy.1 with e e,
    { exact same.2.1.trans e }, { exact e } },
  cases h.change w x with y hy,
  have same := hy.2.1 _ _ _ u (by intro e; cases e),
  cases card.appeared _ _ hy.1 with e e,
  { exact (card.presence _ _ same (when_filled y e)).1 },
  { exact when_filled x e }
end

lemma decode (h : study H A q r) {i : I} {p v : J} (u : used q (field i ff p))
  (w : used q (field i tt v)) (x : R) : ((r x).c i).fits (H.g i) p v :=
begin
  have px := h.holder u w x, refine ⟨px,_⟩,
  intro miss, cases h.change w x with y hy,
  have same := card.tag_same _ _ px (h.holder u w y)
    (hy.2.1 _ _ _ u (by intro e; cases e)).symm,
  cases card.appeared _ _ hy.1 with e e,
  { exact (same.2 miss).trans e }, { exact e }
end

end study
end ds
namespace ds
open site
local attribute [instance] classical.prop_decidable
variables {D R I J : Type} {H : system I} {A : I → Prop}
variables {q : D → site I J} {r : R → H.hand J}

namespace study

lemma endpoint (h : study H A q r) {i : I} {p v : J} (u : used q (field i ff p))
  (w : used q (field i tt v)) (x : R) (y : H.V) (hy : (H.g i).hit ((r x).c i).e y) :
  ∃ z, ((r z).c i).value (H.g i) v = y ∧
       (∀ j,both q j → ((r z).c j).e = ((r x).c j).e) ∧
       (used q site.color → (r z).z = (r x).z) :=
begin
  by_cases eq : y = ((r x).c i).value (H.g i) v,
  { exact ⟨x,eq.symm,λ _ _,rfl,λ _,rfl⟩ },
  cases h.change w x with z hz,
  have same : ∀ j,both q j → ((r z).c j).e = ((r x).c j).e,
  { intros j he, cases he.1 with a ha, cases he.2 with b hb,
    exact (card.tag_same _ _ (h.holder ha hb z) (h.holder ha hb x)
      (hz.2.1 _ _ _ ha (by intro e; cases e))).1 },
  have hit := card.value_hit _ _ ((r z).ok i) (h.decode u w z),
  rw same i ⟨⟨p,u⟩,v,w⟩ at hit,
  refine ⟨z,_,same,hz.2.2⟩, 
  apply (H.g i).only_other (card.value_hit _ _ ((r x).ok i) (h.decode u w x)) hit hy _ eq,
  intro same_value,
  exact hz.1 (card.same_value _ _ ((r z).ok i) ((r x).ok i)
    ((h.holder u w z).trans (h.holder u w x).symm) same_value)
end

lemma edge_move (h : study H A q r) {i : I} (a : both q i)
  (x : R) (y : H.V) (hy : (H.g i).hit ((r x).c i).e y) :
  ∃ t, ((r t).c i).e ≠ ((r x).c i).e ∧ (H.g i).hit ((r t).c i).e y ∧
        (∀ j,both q j → j ≠ i → ((r t).c j).e = ((r x).c j).e) ∧
        (used q site.color → (r t).z = (r x).z) :=
begin
  cases a.1 with p u, cases a.2 with v w, cases h.endpoint u w x y hy with z hz,
  cases h.change u z with t ht,
  have e := card.see_value _ _ (ht.2.1 _ _ _ w (by intro he;cases he)),
  have hit := card.value_hit _ _ ((r t).ok i) (h.decode u w t),
  rw [e,hz.1] at hit,
  refine ⟨t,_,hit,_,λ c,(ht.2.2 c).trans (hz.2.2 c)⟩,
  { intro eq, apply ht.1, exact card.same_tag _ _ (h.decode u w t) (h.decode u w z)
      (eq.trans (hz.2.1 i a).symm) },
  { intros j b ne, cases b.1 with k hk, cases b.2 with m hm,
    apply eq.trans _ (hz.2.1 j b),
    exact (card.tag_same _ _ (h.holder hk hm t) (h.holder hk hm z)
      (ht.2.1 _ _ _ hk (by intro e; cases e; exact ne rfl))).1 }
end

lemma one_pair (h : study H A q r) (p : H.P) {i j : I} (a : both q i) (b : both q j) :
  i = j :=
begin
  by_contra ne,
  let d := λ e f, ∃ x : R, ((r x).c i).e = e ∧ ((r x).c j).e = f,
  cases h.2.1 with x,
  apply p.1 i j ne d _ _ ((r x).c i).e ((r x).c j).e ⟨x,rfl,rfl⟩,
  { intros e f m, cases m with t ht, exact ⟨_,_,(r t).mem,ht⟩ },
  split,
  { intros f e m v hv, cases m with t ht, cases ht with he hf, subst e, subst f,
    cases h.edge_move a t v hv with u hu,
    exact ⟨_,⟨u,rfl,hu.2.2.1 j b (λ e,ne e.symm)⟩,hu.1,hu.2.1⟩ },
  { intros e f m v hv, cases m with t ht, cases ht with he hf, subst e, subst f,
    cases h.edge_move b t v hv with u hu,
    exact ⟨_,⟨u,hu.2.2.1 i a ne,rfl⟩,hu.1,hu.2.1⟩ }
end

lemma no_color (h : study H A q r) (p : H.P) {i : I} (a : both q i) :
  ¬used q site.color :=
begin
  intro u,
  let d := λ e z, ∃ x : R, ((r x).c i).e = e ∧ (r x).z = z,
  cases h.2.1 with x,
  apply p.2 i d _ _ ((r x).c i).e ((r x).z) ⟨x,rfl,rfl⟩,
  { intros e z m, cases m with t ht, cases ht with he eq, subst z,
    exact ⟨_,(r t).mem,he⟩ },
  split,
  { intros z e m v hv, cases m with t ht, cases ht with he hz, subst z, subst e,
    cases h.edge_move a t v hv with y hy,
    exact ⟨_,⟨y,rfl,hy.2.2.2 u⟩,hy.1,hy.2.1⟩ },
  { intro e, apply parallel_full,
    intros z m, cases m with t ht, cases ht with he hz, subst e, subst z,
    cases h.jump u t with y hy, cases a.1 with j hj, cases a.2 with k hk,
    have same := (H.mark_eq (h.real hj)).1 (hy.2 _ hj (by intro eq;cases eq)),
    refine ⟨_,⟨y,(card.tag_same _ _ (h.holder hj hk y) (h.holder hj hk t) same).1,rfl⟩,_⟩,
    intro he, apply hy.1, exact congr_arg sum.inl he }
end

end study
end ds
