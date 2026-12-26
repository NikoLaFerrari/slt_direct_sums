/-
Upper bound for a single factor. A pseudocube containing a tag-slot
pair forces all the endpoint choices and, via moves at the tag, a
second incident edge at each endpoint.
-/
import .Slots
noncomputable theory
namespace ds
open input
local attribute [instance] classical.prop_decidable

variables {I D R : Type} {H : system I} {q : D → input I} {r : R → H.sample}

def survey (H : system I) (q : D → input I) (r : R → H.sample) :=
  cube (H.model.trace q r)

def block (q : D → input I) (i : I) := used q (tag i) ∧ ∃ b, used q (slot i b)

namespace survey

lemma jump (h : survey H q r) {i : input I} (s : used q i) (x : R) :
  ∃ y, H.read (r y) i ≠ H.read (r x) i ∧ 
       ∀ j, used q j → j ≠ i → H.read (r y) j = H.read (r x) j :=
  cube.at_input h s x

lemma no_blank (h : survey H q r) : ¬ used q blank :=
begin
  intro u, cases h.2.1 with x, cases h.jump u x with y hy, exact hy.1 rfl
end

lemma no_slots (h : survey H q r) {i : I} {a b : bool}
  (u : used q (slot i a)) (v : used q (slot i b)) : a = b :=
begin
  by_contra ne,
  have idle : ∀ x : R, H.slotval (r x) i a = (H.g i).root,
  { intro x, by_contra act, cases h.jump v x with y hy,
    have hx : a = (r x).b i := classical.by_contradiction (λ nx,act (H.slot_idle _ _ nx)),
    have eq := H.read_slot (hy.2 _ u (by intro eq; cases eq; exact ne rfl)),
    have ha : a = (r y).b i :=
      classical.by_contradiction (λ ny,act (eq.symm.trans (H.slot_idle _ _ ny))),
    have kx : b ≠ (r x).b i := λ he, ne (hx.trans he.symm),
    have ky : b ≠ (r y).b i := λ he, ne (ha.trans he.symm),
    apply hy.1, rw [system.read,system.read,H.slot_idle _ _ kx,H.slot_idle _ _ ky] },
  cases h.2.1 with x, cases h.jump u x with y hy,
  apply hy.1, rw [system.read,system.read,idle x,idle y]
end

lemma forced (h : survey H q r) {i : I} {b : bool} (t : used q (tag i))
  (u : used q (slot i b)) (x : R) : b = (r x).b i :=
begin
  by_contra nx, cases h.jump u x with y hy,
  have he := (H.read_tag (hy.2 _ t (by intro eq; cases eq))).1,
  have ny : b ≠ (r y).b i := λ eq, nx (eq.trans he),
  apply hy.1, rw [system.read,system.read,H.slot_idle _ _ nx,H.slot_idle _ _ ny]
end

lemma endpoint (h : survey H q r) {i : I} (a : block q i)
  (x : R) (v : H.V) (hit : (H.g i).hit ((r x).w i) v) :
  ∃ y : R, (r y).x i = v ∧ (r y).w i = (r x).w i ∧
    (∀ j, used q (tag j) → (r y).w j = (r x).w j) ∧
    (used q hue → (r y).z = (r x).z) :=
begin
  by_cases eq : v = (r x).x i,
  { exact ⟨x,eq.symm,rfl,λ j hj,rfl,λ u,rfl⟩ },
  cases a.2 with b hb, cases h.jump hb x with y hy,
  have tags := λ j (hj : used q (tag j)), (H.read_tag (hy.2 _ hj (by intro he; cases he))).2,
  have w := tags i a.1,
  have ny : (r y).x i ≠ (r x).x i,
  { intro he, apply hy.1, rw [system.read,system.read,
      H.slot_active _ _ (h.forced a.1 hb y),H.slot_active _ _ (h.forced a.1 hb x),he] },
  have vy := (r y).hit i, rw w at vy,
  exact ⟨y,(H.g i).only_other ((r x).hit i) vy hit ny eq,w,tags,
     λ u,H.read_hue (hy.2 _ u (by intro e; cases e))⟩
end

lemma edge_move (h : survey H q r) {i : I} (a : block q i)
  (x : R) (v : H.V) (hit : (H.g i).hit ((r x).w i) v) :
  ∃ t : R, (r t).w i ≠ (r x).w i ∧ (H.g i).hit ((r t).w i) v ∧
    (∀ j, used q (tag j) → j ≠ i → (r t).w j = (r x).w j) ∧
    (used q hue → (r t).z = (r x).z) :=
begin
  cases h.endpoint a x v hit with y hy, cases a.2 with b hb,
  cases h.jump a.1 y with t ht,
  have act := h.forced a.1 hb t, have ay := h.forced a.1 hb y,
  have eq := H.read_slot (ht.2 _ hb (by intro e; cases e)),
  rw [H.slot_active _ _ act,H.slot_active _ _ ay,hy.1] at eq,
  refine ⟨t,_,eq ▸ (r t).hit i,_,_⟩,
  { intro he, apply ht.1,
    rw [system.read,system.read,←act,←ay,he,hy.2.1] },
  { intros j hj ne, have u : tag j ≠ tag i := λ e,ne (tag.inj e),
    exact (H.read_tag (ht.2 _ hj u)).2.trans (hy.2.2.1 j hj) },
  { intro u, exact (H.read_hue (ht.2 _ u (by intro e; cases e))).trans (hy.2.2.2 u) }
end

end survey
end ds
namespace ds
open input
local attribute [instance] classical.prop_decidable
variables {I D R : Type} {H : system I} {q : D → input I} {r : R → H.sample}

def charge (q : D → input I) : input I → option I
| (tag i) := if block q i then none else some i
| (slot i _) := some i
| hue := none
| blank := none

namespace survey

lemma one_block (h : survey H q r) (p : H.P) {i j : I} (a : block q i) (b : block q j) :
  i = j :=
begin
  by_contra ne,
  let d := λ e f, ∃ x : R, (r x).w i = e ∧ (r x).w j = f,
  cases h.2.1 with x,
  apply p.1 i j ne d _ _ ((r x).w i) ((r x).w j) ⟨x,rfl,rfl⟩,
  { intros e f m, cases m with t ht, exact ⟨_,_,(r t).mem,ht⟩ },
  split,
  { intros f e m v hv, cases m with t ht, cases ht with he hf, subst e, subst f,
    cases h.edge_move a t v hv with u hu,
    exact ⟨_,⟨u,rfl,hu.2.2.1 j b.1 (λ eq,ne eq.symm)⟩,hu.1,hu.2.1⟩ },
  { intros e f m v hv, cases m with t ht, cases ht with he hf, subst e, subst f,
    cases h.edge_move b t v hv with u hu,
    exact ⟨_,⟨u,hu.2.2.1 i a.1 ne,rfl⟩,hu.1,hu.2.1⟩ }
end

lemma no_hue (h : survey H q r) (p : H.P) {i : I} (a : block q i) : ¬used q hue :=
begin
  intro u,
  let d := λ e z, ∃ x : R, (r x).w i = e ∧ (r x).z = z,
  cases h.2.1 with x,
  apply p.2 i d _ _ ((r x).w i) ((r x).z) ⟨x,rfl,rfl⟩,
  { intros e z m, cases m with t ht, cases ht with he eq, subst z,
    exact ⟨_,(r t).mem,he⟩ },
  split,
  { intros z e m v hv, cases m with t ht, cases ht with he hz, subst z, subst e,
    cases h.edge_move a t v hv with y hy,
    exact ⟨_,⟨y,rfl,hy.2.2.2 u⟩,hy.1,hy.2.1⟩ },
  { intro e, apply parallel_full,
    intros z m, cases m with t ht, cases ht with he hz, subst e, subst z,
    cases h.jump u t with y hy,
    refine ⟨_,⟨y,(H.read_tag (hy.2 _ a.1 (by intro eq; cases eq))).2,rfl⟩,_⟩,
    intro he, apply hy.1, rw [system.read,system.read,he] }
end

lemma tag_charge (h : survey H q r) (p : H.P) {i : I} (u : used q (tag i))
  {x : input I} (v : used q x) (eq : charge q (tag i) = charge q x) : tag i = x :=
begin
  rw charge at eq, cases x with j j b,
  { rw charge at eq,
    by_cases bi : block q i; by_cases bj : block q j,
    { exact congr_arg tag (h.one_block p bi bj) },
    { rw [if_pos bi,if_neg bj] at eq, cases eq },
    { rw [if_neg bi,if_pos bj] at eq, cases eq },
    { rw [if_neg bi,if_neg bj] at eq, exact congr_arg tag (option.some.inj eq) } },
  { rw charge at eq, by_cases bi : block q i,
    { rw if_pos bi at eq, cases eq },
    { rw if_neg bi at eq, have e := option.some.inj eq, subst j,
      exact false.elim (bi ⟨u,b,v⟩) } },
  { rw charge at eq, by_cases bi : block q i,
    { exact false.elim (h.no_hue p bi v) },
    { rw if_neg bi at eq, cases eq } },
  { exact false.elim (h.no_blank v) }
end

lemma charge_inj (h : survey H q r) (p : H.P) : function.injective (charge q ∘ q) :=
begin
  intros x y he,
  apply cube.injective h,
  have aux : ∀ a b, used q a → used q b → charge q a = charge q b → a = b,
  { intros a b u v eq, cases a with i i d,
    { exact h.tag_charge p u v eq },
    { cases b with j j c,
      { exact (h.tag_charge p v u eq.symm).symm },
      { have e : i = j := option.some.inj eq, subst j,
        exact congr_arg (slot i) (h.no_slots u v) },
      { cases eq },
      { exact false.elim (h.no_blank v) } },
    { cases b with j j c,
      { exact (h.tag_charge p v u eq.symm).symm },
      { cases eq }, { refl }, { exact false.elim (h.no_blank v) } },
    { exact false.elim (h.no_blank u) } },
  exact aux _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ he
end

end survey

lemma marginal_bound {k : ℕ} (sizeI : size I k) (p : H.P) : H.model.at_most (k+1) :=
begin
  intros m c, cases c with D c, cases c with q c, cases c with R c, cases c with r c,
  have h : survey H q r := c.2,
  exact c.1.le sizeI.opt _ (h.charge_inj p)
end

end ds
