/-
Peeling after routing. Each of the two edges may independently be
replaced by any edge of the path for the chosen copy.
-/
import .Paths
noncomputable theory
namespace ds

variables {T E F V U : Type}
variables {r : route T E V} {s : route T F U} {w : E → F → Prop}
variables {d : edge T E → edge T F → Prop}

def routed (r : route T E V) (s : route T F U) (w : E → F → Prop)
  (u : edge T E) (v : edge T F) : Prop :=
  ∃ A e f, w e f ∧ (u = old A e ∨ r.path A u) ∧ (v = old A f ∨ s.path A v)

def inside (r : route T E V) (s : route T F U) (w : E → F → Prop)
  (d : edge T E → edge T F → Prop) := ∀ u v, d u v → routed r s w u v

lemma inside.flip (h : inside r s w d) : inside s r (revrel w) (revrel d) :=
begin
  intros v u h', cases h u v h' with A q, cases q with e q, cases q with f q,
  exact ⟨A,f,e,q.1,q.2.2,q.2.1⟩
end

lemma inside.fresh (inc : inside r s w d) (st : stable r.graph' s.graph' d)
  (A : copy T) (a : option T) (u : edge T E)
  (h : d u (link A a)) : ¬ r.path A u :=
begin
  apply r.pendant A (st.1 (link A a)) _ u h,
  intros b hb, cases inc b _ hb with C q, cases q with e q, cases q with f q,
  cases q.2.2 with he hf,
  { cases he },
  { have hC := s.link_on_path hf, subst C,
    cases q.2.1 with h h,
    { subst b, exact r.in_zone },
    { exact or.inl h } }
end

/-- After removing path products involving connectors, the opposite
    path has an interior layer avoided by every remaining terminal edge. -/
lemma inside.strip (inc : inside r s w d) (st : stable r.graph' s.graph' d)
  (A : copy T) (x : E) (v : edge T F) (h : d (old A x) v) : ¬ s.path A v :=
begin
  apply s.pendant A (st.2 (old A x)) _ v h,
  intros b hb,
  cases inc _ b hb with C q, cases q with e q, cases q with f q,
  cases q.2.1 with he he,
  { have hC := (old_eq he).1, subst C,
    cases q.2.2 with hf hf,
    { subst b, exact s.in_zone },
    { exact or.inl hf } },
  { cases r.old_on_path he with t ht,
    have layer : level A = down (level C) := congr_arg (@level T) ht.1,
    cases q.2.2 with hf hf,
    { refine or.inr ⟨C,f,hf,_⟩, rw layer, exact (down_twice _).symm },
    { cases hf with hl hv,
      { cases hl with a ha, subst b, exact false.elim (inc.fresh st C a _ hb he) },
      { cases hv with u hu, refine or.inr ⟨source C u,s.tag u,hu,_⟩,
        rw [source_level,layer], exact (down_ne _).symm } } }
end

lemma inside.residual (inc : inside r s w d) (st : stable r.graph' s.graph' d)
  {u : edge T E} {v : edge T F} (h : d u v) :
  (∃ A e f, u = old A e ∧ v = old A f ∧ w e f) ∨
  (∃ C t i, u = r.take C t ∧ v = s.take C i) :=
begin
  cases inc _ _ h with C q, cases q with e q, cases q with f q,
  cases q.2.1 with he he,
  { subst u, cases q.2.2 with hf hf,
    { exact or.inl ⟨C,e,f,rfl,hf,q.1⟩ },
    { exact false.elim (inc.strip st C e _ h hf) } },
  { cases q.2.2 with hf hf,
    { subst v, exact false.elim (inc.flip.strip st.flip C f _ h he) },
    { cases he with hl ht,
      { cases hl with a ha, subst u, exact false.elim (inc.flip.fresh st.flip C a _ h hf) },
      { cases ht with t ht, cases hf with hl hi,
        { cases hl with a ha, subst v, exact false.elim (inc.fresh st C a _ h (or.inr ⟨t,ht⟩)) },
        { cases hi with i hi, exact or.inr ⟨C,t,i,ht,hi⟩ } } } }
end

lemma inside.terminal (inc : inside r s w d) (st : stable r.graph' s.graph' d)
  {u : edge T E} {v : edge T F} (h : d u v) : ∃ A e, u = old A e :=
begin
  cases inc.residual st h with m m,
  { cases m with A m, cases m with e m, cases m with f m, exact ⟨A,e,m.1⟩ },
  { cases m with C m, cases m with t m, cases m with i m, exact ⟨source C t,r.tag t,m.1⟩ }
end

end ds
namespace ds
variables {T E F V U : Type}
variables {r : route T E V} {s : route T F U} {w : E → F → Prop}
variables {d : edge T E → edge T F → Prop}

lemma route.restrict {p : edge T E → Prop} (r : route T E V)
  (d : r.graph'.full p) (cover : ∀ u, p u → ∃ A e, u = old A e) (A : copy T) :
  r.g.full (λ e, p (old A e)) :=
begin
  intros e he x hx,
  cases d _ he _ (r.old_hit A hx) with u hu,
  cases cover u hu.1 with B hb, cases hb with f hb, subst u,
  have eq := (r.hit_old hu.2.2).1, subst B,
  exact ⟨f,hu.1,λ he, hu.2.1 (congr_arg (old A) he),(r.hit_old hu.2.2).2⟩
end

lemma inside.restrict (inc : inside r s w d) (st : stable r.graph' s.graph' d)
  (A B : copy T) : stable r.g s.g (λ e f, d (old A e) (old B f)) :=
⟨λ f, r.restrict (st.1 (old B f)) (λ u h, inc.terminal st h) A,
 λ e, s.restrict (st.2 (old A e)) (λ v h, inc.flip.terminal st.flip h) B⟩

lemma inside.incoming (inc : inside r s w d) (st : stable r.graph' s.graph' d)
  {A B : copy T} (ne : A ≠ B) {e : E} {f : F} (h : d (old A e) (old B f)) :
  ∃ C t i, A = source C t ∧ B = source C i ∧ e = r.tag t :=
begin
  cases inc.residual st h with m m,
  { cases m with C m, cases m with x m, cases m with y m,
    exact false.elim (ne ((old_eq m.1).1.trans (old_eq m.2.1).1.symm)) },
  { cases m with C m, cases m with t m, cases m with i m,
    exact ⟨C,t,i,(old_eq m.1).1,(old_eq m.2).1,(old_eq m.1).2⟩ }
end

lemma inside.diagonal (inc : inside r s w d) (st : stable r.graph' s.graph' d)
  {A B : copy T} {e : E} {f : F} (h : d (old A e) (old B f)) : A = B :=
begin
  by_contra ne,
  cases (inc.restrict st A B).1 f e h _ (r.g.left e) with x hx,
  cases inc.incoming st ne h with C m, cases m with t m, cases m with i m,
  cases inc.incoming st ne hx.1 with D n, cases n with u n, cases n with j n,
  have ht : t ≠ i := λ eq, ne (m.1.trans ((congr_arg (source C) eq).trans m.2.1.symm)),
  have eq := incoming_equal (m.1.symm.trans n.1) (m.2.1.symm.trans n.2.1) ht, subst D,
  have tu := sources_inj C (m.1.symm.trans n.1), subst u,
  exact hx.2.1 (n.2.2.trans m.2.2.symm)
end

lemma routed_peels (r : route T E V) (s : route T F U)
  (p : peels r.g s.g w) (real : ∀ t, w (r.tag t) (s.tag t)) :
  peels r.graph' s.graph' (routed r s w) :=
begin
  intros d inc st u v h,
  change inside r s w d at inc,
  cases inc.terminal st h with A ha, cases ha with e he, subst u,
  cases inc.flip.terminal st.flip h with B hb, cases hb with f hf, subst v,
  have eq := inc.diagonal st h, subst B,
  apply p _ _ (inc.restrict st A A) e f h,
  intros x y hxy,
  cases inc.residual st hxy with m m,
  { cases m with C m, cases m with a m, cases m with b m,
    rw [(old_eq m.1).2,(old_eq m.2.1).2], exact m.2.2 },
  { cases m with C m, cases m with t m, cases m with i m,
    have hi := sources_inj C ((old_eq m.1).1.symm.trans (old_eq m.2).1),
    subst i, rw [(old_eq m.1).2,(old_eq m.2).2], exact real t }
end

end ds
namespace ds
variables {T E V Z : Type}

def routed_color (r : route T E V) (w : E → Z → Prop) (u : edge T E)
  (z : copy T × Z) := ∃ e, w e z.2 ∧ (u = old z.1 e ∨ r.path z.1 u)

lemma routed_color_peels (r : route T E V) {w : E → Z → Prop}
  (p : peels r.g (parallel Z) w) :
  peels r.graph' (parallel (copy T × Z)) (routed_color r w) :=
begin
  intros d inc st,
  have clean : ∀ u c, d u c → ∃ e, u = old c.1 e ∧ w e c.2,
  { intros u c h, cases inc _ _ h with e he,
    cases he.2 with heq hp,
    { exact ⟨e,heq,he.1⟩ },
    { exfalso, apply r.pendant c.1 (st.1 c) _ u h hp,
      intros v hv, cases inc _ _ hv with f hf,
      cases hf.2 with heq h,
      { subst v, exact r.in_zone },
      { exact or.inl h } } },
  intros u c h, cases c with A z,
  cases clean _ _ h with e he, cases he with he hw, subst u,
  apply p (λ f y, d (old A f) (A,y)) _ _ e z h,
  { intros f y hfy, cases clean _ _ hfy with b hb, 
    rw [(old_eq hb.1).2], exact hb.2 },
  { split,
    { intro y, apply r.restrict (st.1 (A,y)) _ A,
      intros v hv, cases clean _ _ hv with f hf, exact ⟨A,f,hf.1⟩ },
    { intro f, apply parallel_full,
      intros y hy, cases st.2 _ _ hy ff (parallel_hit _ _ ff) with c hc,
      cases c with B b, cases clean _ _ hc.1 with a ha,
      have eq : A = B := (old_eq ha.1).1, subst B,
      exact ⟨b,hc.1,λ he, hc.2.1 (congr_arg (prod.mk A) he)⟩ } }
end

end ds
