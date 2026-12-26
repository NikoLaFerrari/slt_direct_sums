/-
Paths through copies of one graph. H is the end of a traversal and L is
its start. The connector indexed by a runs from H(a) to L(step a).
At the dummy index none these are the new root and the old root.
-/
import .Layers
import .Graphs
noncomputable theory
namespace ds
open function

abbreviation edge (T E : Type) := (copy T × E) ⊕ (copy T × option T)
abbreviation vertex (T V : Type) := option (copy T × V)

variables {T E V : Type}

def old (B : copy T) (e : E) : edge T E := sum.inl (B,e)
def link (B : copy T) (a : option T) : edge T E := sum.inr (B,a)
def vert (B : copy T) (x : V) : vertex T V := some (B,x)

lemma old_eq {A B : copy T} {e f : E} (h : old A e = old B f) :
  A = B ∧ e = f :=
begin
  have t := sum.inl.inj h, exact ⟨congr_arg prod.fst t, congr_arg prod.snd t⟩
end

lemma link_eq {A B : copy T} {a b : option T} (h : @link T E A a = link B b) :
  A = B ∧ a = b :=
begin
  have t := sum.inr.inj h, exact ⟨congr_arg prod.fst t, congr_arg prod.snd t⟩
end

lemma vert_eq {A B : copy T} {x y : V} (h : vert A x = vert B y) :
  A = B ∧ x = y :=
begin
  have t := option.some.inj h, exact ⟨congr_arg prod.fst t, congr_arg prod.snd t⟩
end

structure route (T E V : Type) :=
(g : graph E V)
(tag : T → E)
(c : tour T)

namespace route
variables (r : route T E V)

def H (A : copy T) : option T → vertex T V
| none := none
| (some t) := vert (source A t) (r.g.hi (r.tag t))

def L (A : copy T) : option T → vertex T V
| none := vert A r.g.root
| (some t) := vert (source A t) (r.g.lo (r.tag t))

lemma H_inj (A : copy T) : injective (r.H A) :=
begin
  intros a b h, cases a with s; cases b with t,
  { refl }, { cases h }, { cases h },
  { exact congr_arg some (sources_inj A (vert_eq h).1) }
end

lemma L_inj (A : copy T) : injective (r.L A) :=
begin
  intros a b h, cases a with s; cases b with t,
  { refl },
  { exact false.elim (source_ne A t (vert_eq h).1.symm) },
  { exact false.elim (source_ne A s (vert_eq h).1) },
  { exact congr_arg some (sources_inj A (vert_eq h).1) }
end

lemma separate (A : copy T) (a b : option T) : r.H A a ≠ r.L A b :=
begin
  intro h, cases a with s; cases b with t,
  { cases h }, { cases h },
  { exact source_ne A s (vert_eq h).1 },
  { have hs := sources_inj A (vert_eq h).1, subst t,
    exact r.g.sep (r.tag s) (vert_eq h).2.symm }
end

def lo : edge T E → vertex T V
| (sum.inl (A,e)) := vert A (r.g.lo e)
| (sum.inr (A,a)) := r.H A a

def hi : edge T E → vertex T V
| (sum.inl (A,e)) := vert A (r.g.hi e)
| (sum.inr (A,a)) := r.L A (r.c.step a)

def graph' : graph (edge T E) (vertex T V) :=
⟨none, r.lo, r.hi, begin
   intro w, cases w with p p,
   { cases p with A e, intro h, exact r.g.sep e (vert_eq h).2 },
   { cases p with A a, exact r.separate A a (r.c.step a) }
 end⟩

def take (A : copy T) (t : T) : edge T E := old (source A t) (r.tag t)
def path (A : copy T) (w : edge T E) : Prop :=
  (∃ a, w = link A a) ∨ (∃ t, w = r.take A t)

lemma on_link (A : copy T) (a : option T) : r.path A (link A a) :=
  or.inl ⟨a,rfl⟩

lemma on_take (A : copy T) (a : T) : r.path A (r.take A a) :=
  or.inr ⟨a,rfl⟩

lemma old_on_path {A B : copy T} {e : E} (h : r.path A (old B e)) :
  ∃ t, B = source A t ∧ e = r.tag t :=
begin
  cases h with h h,
  { cases h with a ha, cases ha },
  { cases h with t ht, exact ⟨t, old_eq ht⟩ }
end

lemma link_on_path {A B : copy T} {a : option T} (h : r.path A (link B a)) : B = A :=
begin
  cases h with h h,
  { cases h with b hb, exact (link_eq hb).1 },
  { cases h with t ht, cases ht }
end

lemma disjoint (A : copy T) (e : E) : ¬ r.path A (old A e) :=
begin
  intro h, cases r.old_on_path h with t ht,
  exact source_ne A t ht.1.symm
end

end route
end ds
namespace ds
namespace route
variables {T E V : Type} (r : route T E V)

lemma hit_old {A B : copy T} {e : E} {x : V}
  (h : r.graph'.hit (old B e) (vert A x)) : A = B ∧ r.g.hit e x :=
begin
  cases h with h h,
  { exact ⟨(vert_eq h).1, or.inl (vert_eq h).2⟩ },
  { exact ⟨(vert_eq h).1, or.inr (vert_eq h).2⟩ }
end

lemma old_hit (A : copy T) {e : E} {x : V} (h : r.g.hit e x) :
  r.graph'.hit (old A e) (vert A x) :=
begin
  cases h with h h,
  { exact or.inl (congr_arg (vert A) h) },
  { exact or.inr (congr_arg (vert A) h) }
end

lemma link_H (A : copy T) (a : option T) : r.graph'.hit (link A a) (r.H A a) :=
  or.inl rfl
lemma link_L (A : copy T) {a b : option T} (h : r.c.step a = b) :
  r.graph'.hit (link A a) (r.L A b) := or.inr (congr_arg (r.L A) h.symm)
lemma take_H (A : copy T) (t : T) : r.graph'.hit (r.take A t) (r.H A (some t)) :=
  or.inr rfl
lemma take_L (A : copy T) (t : T) : r.graph'.hit (r.take A t) (r.L A (some t)) :=
  or.inl rfl

def join (A : copy T) (p : E → Prop) (w : edge T E) : Prop :=
  r.path A w ∨ ∃ e, p e ∧ w = old A e

lemma attach (A : copy T) {p : E → Prop} (d : r.g.rooted p) :
  r.graph'.rooted (r.join A p) :=
begin
  refine ⟨⟨link A none,or.inl (r.on_link A none),r.link_H A none⟩,_⟩,
  intros w hw x hx nx, cases hw with path terminal,
  { cases path with conn take,
    { cases conn with a ha, subst w,
      cases hx with h h,
      { change x = r.H A a at h, subst x,
        cases a with t,
        { exact false.elim (nx rfl) },
        { exact ⟨r.take A t, or.inl (r.on_take A t),
            by intro he; cases he, r.take_H A t⟩ } },
      { change x = r.L A (r.c.step a) at h, subst x,
        cases h : r.c.step a with t,
        { cases d.1 with e he,
          exact ⟨old A e,or.inr ⟨e,he.1,rfl⟩,by intro he; cases he,r.old_hit A he.2⟩ },
        { exact ⟨r.take A t, or.inl (r.on_take A t),
            by intro he; cases he, r.take_L A t⟩ } } },
    { cases take with t ht, subst w,
      cases hx with h h, 
      { subst x, cases r.c.onto (some t) with a ha,
        exact ⟨link A a, or.inl (r.on_link A a), by intro he; cases he,r.link_L A ha⟩ },
      { subst x, exact ⟨link A (some t), or.inl (r.on_link A _), by intro he; cases he,
          r.link_H A (some t)⟩ } } },
  { cases terminal with e he, cases he with hp eq, subst w,
    have local_hit : ∃ y, x = vert A y ∧ r.g.hit e y,
    { cases hx with h h,
      { exact ⟨r.g.lo e,h,r.g.left e⟩ },
      { exact ⟨r.g.hi e,h,r.g.right e⟩ } },
    cases local_hit with y hy, cases hy with xy ey, subst x,
    by_cases hr : y = r.g.root,
    { subst y, cases r.c.onto none with a ha,
      exact ⟨link A a,or.inl (r.on_link A a),by intro he; cases he,r.link_L A ha⟩ },
    { cases d.2 e hp y ey hr with f hf, 
      exact ⟨old A f,or.inr ⟨f,hf.1,rfl⟩,λ h, hf.2.1 (old_eq h).2,
         r.old_hit A hf.2.2⟩ } }
end

end route
end ds
namespace ds
namespace route
variables {T E V : Type} (r : route T E V)

/-- Edges permitted in a fiber while testing a path. Off-path edges
    must belong to terminal graphs outside the interior layer. -/
def zone (A : copy T) (w : edge T E) : Prop :=
  r.path A w ∨ ∃ B e, w = old B e ∧ level B ≠ down (level A)

lemma in_zone {A : copy T} {e : E} : r.zone A (old A e) :=
  or.inr ⟨A,e,rfl,(down_ne (level A)).symm⟩

lemma at_H {A : copy T} {w : edge T E} {a : option T}
  (h : r.zone A w) (hit : r.graph'.hit w (r.H A a)) :
  w = link A a ∨ ∃ t, a = some t ∧ w = r.take A t :=
begin
  cases h with hp ho,
  { cases hp with hc ht,
    { cases hc with b hb, subst w, cases hit with eq eq,
      { exact or.inl (congr_arg (link A) (r.H_inj A eq).symm) },
      { exact false.elim (r.separate A a (r.c.step b) eq) } },
    { cases ht with t he, subst w, cases hit with eq eq,
      { exact false.elim (r.separate A a (some t) eq) },
      { exact or.inr ⟨t,r.H_inj A eq,rfl⟩ } } },
  { cases ho with B ho, cases ho with e he, cases he with hw hn, subst w,
    cases a with t,
    { cases hit with he he; cases he },
    { have hi : source A t = B := (r.hit_old hit).1,
      exact false.elim (hn (congr_arg (@level T) hi.symm)) } }
end

lemma at_L {A : copy T} {w : edge T E} {t : T}
  (h : r.zone A w) (hit : r.graph'.hit w (r.L A (some t))) :
  w = r.take A t ∨ ∃ a, r.c.step a = some t ∧ w = link A a :=
begin
  cases h with hp ho,
  { cases hp with hc ht,
    { cases hc with b hb, subst w, cases hit with eq eq,
      { exact false.elim (r.separate A b (some t) eq.symm) },
      { exact or.inr ⟨b,(r.L_inj A eq).symm,rfl⟩ } },
    { cases ht with u he, subst w, cases hit with eq eq,
      { have e : some t = some u := r.L_inj A eq,
        exact or.inl (congr_arg (r.take A) (option.some.inj e).symm) },
      { exact false.elim (r.separate A (some u) (some t) eq.symm) } } },
  { cases ho with B ho, cases ho with e he, cases he with hw hn, subst w,
    have hi : source A t = B := (r.hit_old hit).1,
    exact false.elim (hn (congr_arg (@level T) hi.symm)) }
end

lemma pendant (A : copy T) {p : edge T E → Prop} (d : r.graph'.full p)
  (cover : ∀ w, p w → r.zone A w) :
  ∀ w, p w → r.path A w → false :=
begin
  have stopH : ∀ a, (∀ t, a = some t → ¬ p (r.take A t)) → ¬ p (link A a),
  { intros a ht h, cases d _ h _ (r.link_H A a) with f hf,
    cases r.at_H (cover f hf.1) hf.2.2 with he he,
    { exact hf.2.1 he },
    { cases he with t he, cases he with ha he, subst f, exact ht t ha hf.1 } },
  have stopL : ∀ a t, r.c.step a = some t → ¬ p (link A a) → ¬ p (r.take A t),
  { intros a t ha hn h, cases d _ h _ (r.take_L A t) with f hf,
    cases r.at_L (cover f hf.1) hf.2.2 with he he,
    { exact hf.2.1 he },
    { cases he with b he, cases he with hb he, subst f,
      have eq := r.c.inj (hb.trans ha.symm), subst b, exact hn hf.1 } },
  have all : ∀ a, ¬ p (link A a),
  { apply r.c.reach (λ a, ¬ p (link A a)),
    { exact stopH none (by intros t h; cases h) },
    { intros a ha, exact stopH _ (λ t ht, stopL a t ht ha) } },
  intros w hw h, cases h with hc ht,
  { cases hc with a ha, subst w, exact all a hw },
  { cases ht with t he, subst w, cases r.c.onto (some t) with a ha,
    exact stopL a t ha (all a) hw }
end

end route
end ds
