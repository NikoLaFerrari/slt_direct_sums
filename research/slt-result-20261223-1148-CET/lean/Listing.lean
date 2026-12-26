/-
Finite types and a cyclic listing. This development needs only the core
library of Lean 3.51.1. No decidability or finiteness axioms are added.
-/
noncomputable theory
namespace ds
open function
local attribute [instance] classical.prop_decidable

variables {α β : Type}

def listed (α : Type) := ∃ xs : list α, ∀ x, x ∈ xs

lemma memmap (f : α → β) {a : α} {l : list α} (ha : a ∈ l) :
  f a ∈ l.map f :=
begin
  induction l with x xs ih,
  { cases ha },
  { cases ha with h h,
    { subst a, exact or.inl rfl },
    { exact or.inr (ih h) } }
end

lemma membind (f : α → list β) {a : α} {b : β} {l : list α}
  (ha : a ∈ l) (hb : b ∈ f a) : b ∈ l.bind f :=
begin
  induction l with x xs ih,
  { cases ha },
  { rw [list.cons_bind, list.mem_append],
    cases ha with h h,
    { subst a, exact or.inl hb },
    { exact or.inr (ih h) } }
end

lemma listed_empty : listed empty := ⟨[], λ x, empty.rec _ x⟩
lemma listed_unit : listed unit := ⟨[()], by intro x; cases x; exact or.inl rfl⟩
lemma listed_bool : listed bool :=
  ⟨[ff, tt], by intro x; cases x; simp⟩

lemma listed.prod (h : listed α) (k : listed β) : listed (α × β) :=
begin
  cases h with xs a,
  cases k with ys b,
  refine ⟨xs.bind (λ x, ys.map (prod.mk x)), _⟩,
  intro p, cases p with i j,
  exact membind _ (a i) (memmap (prod.mk i) (b j))
end

lemma listed.sum (h : listed α) (k : listed β) : listed (α ⊕ β) :=
begin
  cases h with xs a,
  cases k with ys b,
  refine ⟨xs.map sum.inl ++ ys.map sum.inr, _⟩,
  intro p, rw list.mem_append, cases p with i j,
  { exact or.inl (memmap _ (a i)) },
  { exact or.inr (memmap _ (b j)) }
end

lemma listed.opt (h : listed α) : listed (option α) :=
begin
  cases h with xs a,
  refine ⟨none :: xs.map some, _⟩,
  intro p, cases p with i,
  { exact or.inl rfl },
  { exact or.inr (memmap _ (a i)) }
end

lemma listed.surj (h : listed α) (f : α → β) (hf : surjective f) :
  listed β :=
begin
  cases h with xs a,
  refine ⟨xs.map f, _⟩,
  intro b, cases hf b with x hx, rw ←hx,
  exact memmap f (a x)
end

lemma listed.sub (h : listed α) (p : α → Prop) : listed {x : α // p x} :=
begin
  by_cases hex : ∃ a, p a,
  { cases hex with a ha,
    let f : α → {x : α // p x} := λ u, if hu : p u then ⟨u, hu⟩ else ⟨a, ha⟩,
    apply h.surj f,
    intro b, cases b with u hu, refine ⟨u, _⟩, simp [f, hu] },
  { refine ⟨[], _⟩, intro x, exact false.elim (hex ⟨x.val,x.property⟩) }
end

def put (f : α → β) (a : α) (b : β) : α → β :=
  λ t, if t = a then b else f t

@[simp] lemma put_self (f : α → β) (a : α) (b : β) : put f a b a = b :=
  by simp [put]

lemma put_ne (f : α → β) {a t : α} (b : β) (h : t ≠ a) :
  put f a b t = f t := if_neg h

lemma listed.funspace (h : listed α) (k : listed β) : listed (α → β) :=
begin
  cases h with xs a,
  cases k with ys b,
  by_cases hex : nonempty (α → β),
  { cases hex with f,
    have tab : ∀ l : list α, ∃ table : list (α → β),
      ∀ g : α → β, ∃ t : α → β, t ∈ table ∧ ∀ i ∈ l, t i = g i,
    { intro l, induction l with x t ih,
      { exact ⟨[f], λ g, ⟨f, or.inl rfl, λ x hx, false.elim hx⟩⟩ },
      { cases ih with ts hs,
        refine ⟨ts.bind (λ u, ys.map (put u x)), _⟩,
        intro g, cases hs g with u hu, cases hu with hm he,
        refine ⟨put u x (g x), membind _ hm (memmap _ (b (g x))), _⟩,
        intros i hi, by_cases eq : i = x,
        { subst i, exact put_self u x (g x) },
        { rw put_ne u _ eq, exact he i (or.resolve_left hi eq) } } },
    cases tab xs with ts hs, refine ⟨ts, _⟩,
    intro g, cases hs g with t ht, cases ht with hm he,
    have : t = g := funext (λ x, he x (a x)),
    exact this ▸ hm },
  { exact ⟨[], λ g, false.elim (hex ⟨g⟩)⟩ }
end

end ds

namespace ds
open function
local attribute [instance] classical.prop_decidable
noncomputable theory
variables {α : Type}

structure tour (α : Type) :=
(step : option α → option α)
(inj : injective step)
(onto : surjective step)
(reach : ∀ p : option α → Prop, p none →
  (∀ a, p a → p (step a)) → ∀ a, p a)

def swap_root (t : α) : option α → option α
| none := some t
| (some u) := if u = t then none else some u

lemma swap_twice (t : α) (a : option α) : swap_root t (swap_root t a) = a :=
begin
  cases a with u,
  { simp [swap_root] },
  { by_cases h : u = t,
    { subst u, simp [swap_root] },
    { simp [swap_root,h] } }
end

lemma partial_tour (xs : list α) :
  ∃ f : option α → option α, injective f ∧ surjective f ∧
    (∀ a, a ∉ xs → f (some a) = some a) ∧
    (∀ p : option α → Prop, p none →
      (∀ a, p a → p (f a)) → ∀ t ∈ xs, p (some t)) :=
begin
  induction xs with x xs ih,
  { refine ⟨id, λ u v h, h, λ t, ⟨t,rfl⟩, λ u h, rfl, _⟩,
    intros p h k t ht, cases ht },
  cases ih with f h, cases h with inj h, cases h with onto h,
  cases h with outside reach,
  by_cases hx : x ∈ xs,
  { refine ⟨f,inj,onto,_,_⟩,
    { exact λ a h, outside a (λ ha, h (or.inr ha)) },
    { intros p h k t ht,
      cases ht with hm hm,
      { subst t, exact reach p h k x hx },
      { exact reach p h k t hm } } },
  { let g := f ∘ swap_root x,
    have start : g none = some x := outside x hx,
    have back : g (some x) = f none := by simp [g,swap_root],
    refine ⟨g,_,_,_,_⟩,
    { intros u v huv,
      have h := congr_arg (swap_root x) (inj huv),
      rw [swap_twice,swap_twice] at h, exact h },
    { intro u, cases onto u with a ha, refine ⟨swap_root x a,_⟩,
      show f (swap_root x (swap_root x a)) = u,
      rw [swap_twice,ha] },
    { intros a h,
      have ne : a ≠ x := λ he, h (or.inl he),
      have m : a ∉ xs := λ he, h (or.inr he),
      simp [g, swap_root, ne, outside a m] },
    { intros p h k t ht,
      have px : p (some x) := start ▸ k none h,
      cases ht with hm hm,
      { subst t, exact px },
      apply reach p h _ t hm,
      intros a ha, cases a with u,
      { exact back ▸ k (some x) px },
      { by_cases hu : u = x,
        { subst u, rw outside x hx, exact px },
        { have e : g (some u) = f (some u) := by simp [g,swap_root,hu],
          exact e ▸ k (some u) ha } } } }
end

def listed.tour (h : listed α) : tour α :=
classical.choice (show nonempty (tour α), from
begin
  cases h with xs a,
  cases partial_tour xs with f hf, cases hf with inj hf,
  cases hf with onto hf,
  refine ⟨⟨f, inj, onto, _⟩⟩, intros p h k u,
  cases u with t,
  { exact h },
  { exact hf.2 p h k t (a t) }
end)

end ds
