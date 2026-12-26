/-
A graph is specified by endpoint maps. Different names may give parallel
edges. Stability means that all nonempty fibers on both sides have
minimum degree two on the vertices they use, roots included.
-/
import .Listing
namespace ds

structure graph (E V : Type) :=
(root : V)
(lo hi : E → V)
(sep : ∀ e, lo e ≠ hi e)

variables {E F V U : Type}
def graph.hit (g : graph E V) (e : E) (x : V) :=
  x = g.lo e ∨ x = g.hi e

lemma graph.left (g : graph E V) (e : E) : g.hit e (g.lo e) := or.inl rfl
lemma graph.right (g : graph E V) (e : E) : g.hit e (g.hi e) := or.inr rfl

def graph.full (g : graph E V) (p : E → Prop) : Prop :=
  ∀ e, p e → ∀ x, g.hit e x → ∃ f, p f ∧ f ≠ e ∧ g.hit f x

def graph.rooted (g : graph E V) (p : E → Prop) : Prop :=
  (∃ e, p e ∧ g.hit e g.root) ∧
  ∀ e, p e → ∀ x, g.hit e x → x ≠ g.root → ∃ f, p f ∧ f ≠ e ∧ g.hit f x

def stable (g : graph E V) (k : graph F U) (d : E → F → Prop) : Prop :=
  (∀ f, g.full (λ e, d e f)) ∧ (∀ e, k.full (d e))

def peels (g : graph E V) (k : graph F U) (w : E → F → Prop) : Prop :=
  ∀ d : E → F → Prop, (∀ e f, d e f → w e f) → stable g k d →
    ∀ e f, d e f → false

def revrel (d : E → F → Prop) (f : F) (e : E) := d e f

lemma stable.flip {g : graph E V} {k : graph F U} {d : E → F → Prop}
  (h : stable g k d) : stable k g (revrel d) := ⟨h.2,h.1⟩

lemma peels.flip {g : graph E V} {k : graph F U} {d : E → F → Prop}
  (h : peels g k d) : peels k g (revrel d) :=
  λ w hw s f e he, h (revrel w) (λ a b hab, hw b a hab) s.flip e f he

lemma peels.restrict {g : graph E V} {k : graph F U} {d w : E → F → Prop}
  (h : peels g k w) (hd : ∀ e f, d e f → w e f) : peels g k d :=
  λ u hu s, h u (λ e f h, hd e f (hu e f h)) s

def parallel (Z : Type) : graph Z bool :=
  ⟨ff, λ _, ff, λ _, tt, λ z, bool.ff_ne_tt⟩

lemma parallel_hit (Z : Type) (z : Z) (x : bool) :
  (parallel Z).hit z x := by cases x; [exact or.inl rfl, exact or.inr rfl]

lemma parallel_full {Z : Type} {p : Z → Prop}
  (h : ∀ z, p z → ∃ y, p y ∧ y ≠ z) : (parallel Z).full p :=
begin
  intros z hz x hx,
  cases h z hz with y hy,
  exact ⟨y,hy.1,hy.2,parallel_hit Z y x⟩
end

lemma full.unique {g : graph E V} {p : E → Prop} (d : g.full p) {x : V}
  (h : ∀ e f, p e → p f → g.hit e x → g.hit f x → e = f)
  (e : E) (he : p e) (hx : g.hit e x) : false :=
begin
  cases d e he x hx with f hf,
  exact hf.2.1 (h f e hf.1 he hf.2.2 hx)
end

end ds
