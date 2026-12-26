/-
Doubling a relation, marking the two copies with separate colors.
The copies may share vertices, since each fixed edge identifies its copy.
-/
import .Lift
noncomputable theory
namespace ds
open function

variables {E F V U M N X Y : Type}

structure twins (g : graph E V) (G : graph M X) :=
(name : bool → E → M)
(inc : V → X)
(distinct : ∀ b c e f, name b e = name c f → b = c ∧ e = f)
(inj : injective inc)
(root : inc g.root = G.root)
(left : ∀ b e, inc (g.lo e) = G.lo (name b e))
(right : ∀ b e, inc (g.hi e) = G.hi (name b e))

namespace twins
variables {g : graph E V} {k : graph F U} {G : graph M X} {K : graph N Y}
variables (a : twins g G) (b : twins k K)

lemma push (c : bool) {e : E} {x : V} (h : g.hit e x) :
  G.hit (a.name c e) (a.inc x) :=
begin
  cases h with h h, 
  { subst x, exact or.inl (a.left c e) },
  { subst x, exact or.inr (a.right c e) }
end

lemma pull {c : bool} {e : E} {x : V} (h : G.hit (a.name c e) (a.inc x)) :
  g.hit e x :=
begin
  cases h with h h,
  { exact or.inl (a.inj (h.trans (a.left _ _).symm)) },
  { exact or.inr (a.inj (h.trans (a.right _ _).symm)) }
end

lemma rooted (c : bool) {p : E → Prop} {q : M → Prop} (d : g.rooted p)
  (sub : ∀ e, p e → q (a.name c e)) {e : E} (he : p e) :
  (∃ f, q f ∧ G.hit f G.root) ∧
   ∀ y, G.hit (a.name c e) y → y ≠ G.root →
     ∃ f, q f ∧ f ≠ a.name c e ∧ G.hit f y :=
begin
  split,
  { cases d.1 with f hf, refine ⟨a.name c f,sub f hf.1,_⟩,
    rw ←a.root, exact a.push c hf.2 },
  { intros y hy ne,
    have pre : ∃ x, a.inc x = y ∧ g.hit e x,
    { cases hy with hy hy,
      { exact ⟨g.lo e,(a.left _ _).trans hy.symm,g.left e⟩ },
      { exact ⟨g.hi e,(a.right _ _).trans hy.symm,g.right e⟩ } },
    cases pre with x hx, cases hx with heq hx, subst y,
    have nx : x ≠ g.root := λ h, ne ((congr_arg a.inc h).trans a.root),
    cases d.2 e he x hx nx with f hf,
    exact ⟨a.name c f,sub f hf.1,λ eq, hf.2.1 (a.distinct _ _ _ _ eq).2,a.push c hf.2.2⟩ }
end

lemma full (c : bool) {p : M → Prop} (d : G.full p)
  (sub : ∀ u, p u → ∃ e, u = a.name c e) :
  g.full (λ e, p (a.name c e)) :=
begin
  intros e he x hx, cases d _ he _ (a.push c hx) with u hu,
  cases sub u hu.1 with f hf, subst u,
  exact ⟨f,hu.1,λ eq,hu.2.1 (congr_arg (a.name c) eq),a.pull hu.2.2⟩
end

lemma pair {w : E → F → Prop} {v : M → N → Prop}
  (d : peels g k w)
  (cover : ∀ u t, v u t → ∃ c e f, w e f ∧ u = a.name c e ∧ t = b.name c f) :
  peels G K v :=
begin
  intros D sub st u t h, cases cover _ _ (sub _ _ h) with c hc,
  cases hc with e hc, cases hc with f hc, cases hc with hw hc,
  cases hc with hu ht, subst u, subst t,
  apply d (λ x y, D (a.name c x) (b.name c y)) _ _ e f h,
  { intros x y he, cases cover _ _ (sub _ _ he) with r hr, cases hr with i hr,
    cases hr with j hr, rw [(a.distinct _ _ _ _ hr.2.1).2,(b.distinct _ _ _ _ hr.2.2).2],
    exact hr.1 },
  split,
  { intro y, apply a.full c (st.1 _) _, intros u hu,
    cases cover _ _ (sub _ _ hu) with r hr, cases hr with i hr, cases hr with j hr,
    have eq := (b.distinct _ _ _ _ hr.2.2).1, subst r, exact ⟨i,hr.2.1⟩ },
  { intro x, apply b.full c (st.2 _) _, intros t ht,
    cases cover _ _ (sub _ _ ht) with r hr, cases hr with i hr, cases hr with j hr,
    have eq := (a.distinct _ _ _ _ hr.2.1).1, subst r, exact ⟨j,hr.2.2⟩ }
end

end twins
end ds
