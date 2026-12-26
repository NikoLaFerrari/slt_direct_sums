/-
Two systems of choices on complementary levels of a Boolean cube.
The one- and two-position overlap rules imply exactly one system
can take the empty value. Application to common directed repairs.
-/
import .GraphCut
noncomputable theory
namespace ds
namespace oc
local attribute [instance, priority 10] classical.prop_decidable

def pointset := ℕ → Prop
def inside (F U : pointset) := ∀ j, F j → U j
def out (F G : pointset) : pointset := λ j, F j ∧ ¬ G j
def ad (F : pointset) (i : ℕ) : pointset := λ j, j = i ∨ F j
def rm (F : pointset) (i : ℕ) : pointset := λ j, F j ∧ j ≠ i

def card (F : pointset) (a : ℕ) :=
  ∃ l : list ℕ, simple l ∧ (∀ i, i ∈ l ↔ F i) ∧ l.length = a
def level (U : pointset) (a : ℕ) (F : pointset) := inside F U ∧ card F a

variables {N U S V T F G H : pointset} {a b k l n m i j y z : ℕ}

lemma card.up (f : card F a) (h : ¬ F i) : card (ad F i) (a+1) :=
begin
  cases f with t f,
  refine ⟨i::t, ⟨λ g,h ((f.2.1 i).1 g), f.1⟩, _,congr_arg nat.succ f.2.2⟩,
  intro j, rw [list.mem_cons_iff, f.2.1 j], refl
end

lemma card.down (f : card F (a+1)) (h : F i) : card (rm F i) a :=
begin
  cases f with t f,
  refine ⟨keep (λ j,j ≠ i) t,f.1.keep _,_,nat.succ.inj
   ((gw.remove_length f.1 ((f.2.1 _).2 h)).trans f.2.2)⟩,
  intro j, rw [kept, f.2.1 j], refl
end

lemma card.le (f : card F a) (g : card G b) (h : inside F G) : a ≤ b :=
begin
  cases f with t f, cases g with r g, rw [←f.2.2,←g.2.2],
  exact f.1.le (λ i e,(g.2.1 i).2 (h i ((f.2.1 i).1 e)))
end

lemma card.eq (f : card F a) (g : card G a) (h : inside F G) : F = G :=
begin
  apply funext, intro i, apply propext, refine ⟨h i,_⟩, intro e,
  by_contra v,
  apply nat.not_succ_le_self a, apply (f.up v).le g,
  intros j b, cases b with r r, { rw r, exact e }, { exact h j r }
end

lemma card.some (f : card F (a+1)) : ∃ i,F i :=
begin
  cases f with t f, cases t with x t,
  { exact false.elim (nat.succ_ne_zero a f.2.2.symm) },
  { exact ⟨x,(f.2.1 x).1 (or.inl rfl)⟩ }
end

lemma card.minus (f : card F a) (u : card U (a+b)) (h : inside F U) :
    card (out U F) b :=
begin
  cases u with t u,
  have gu : card F (keep F t).length,
  { refine ⟨keep F t,u.1.keep _,_,rfl⟩, intro i,
    exact ⟨λ v,(kept.1 v).2,λ v,kept.2 ⟨(u.2.1 i).2 (h i v),v⟩⟩ },
  have g : (keep F t).length = a :=
    le_antisymm (gu.le f (λ _ e,e)) (f.le gu (λ _ e,e)),
  refine ⟨keep (λ j, ¬ F j) t,u.1.keep _,_,_⟩,
  { intro i, rw [kept,u.2.1], refl },
  { have s := total_split t F, unfold number at s, rw [u.2.2,g] at s, exact nat.add_left_cancel s }
end

lemma level.up (f : level U a F) (e : U i) (q : ¬ F i) :
    level U (a+1) (ad F i) :=
  ⟨λ j g,g.elim (λ r,r.symm ▸ e) (f.1 j),f.2.up q⟩

lemma level.down (f : level U (a+1) F) (e : F i) : level U a (rm F i) :=
  ⟨λ j g,f.1 j g.1,f.2.down e⟩

lemma level.extend (f : level (rm U i) a F) (e : U i) :
    level U (a+1) (ad F i) :=
  level.up ⟨λ j g,(f.1 j g).1,f.2⟩ e (λ h,(f.1 i h).2 rfl)

lemma level.incl (f : level (rm U i) a F) : level U a F :=
  ⟨λ j g,(f.1 j g).1,f.2⟩

lemma drop_add (e : ¬ F i) : rm (ad F i) i = F :=
begin
  apply funext, intro j, apply propext,
  exact ⟨λ t,t.1.resolve_left t.2,λ v,⟨or.inr v,λ w,e (w ▸ v)⟩⟩
end

lemma out_inside : inside (out U F) U := λ _ h,h.1

lemma double_out (e : inside F U) : out U (out U F) = F :=
begin
  apply funext, intro j, apply propext, refine ⟨_,λ v,⟨e j v,λ t,t.2 v⟩⟩,
  intro v, by_contra g, exact v.2 ⟨v.1,g⟩
end

def pick := pointset → pointset
def full (N : pointset) (k : ℕ) (C : pick) :=
  ∀ F, level N k F → ∃ i, F i ∧ C F i
def alone (N : pointset) (k : ℕ) (C : pick) (i : ℕ) :=
  ∃ F, level N k F ∧ F i ∧ C F i ∧ ∀ j, F j → C F j → j = i

def meet1 (F G : pointset) (i : ℕ) := F i ∧ G i ∧ ∀ j,F j → G j → j = i
def meet2 (F G : pointset) (i j : ℕ) :=
  i ≠ j ∧ F i ∧ G i ∧ F j ∧ G j ∧ ∀ x,F x → G x → x = i ∨ x = j

structure pair (N : pointset) (a b : ℕ) (C D : pick) : Prop :=
(count : card N (a+b+1))
(opp : ∀ F G, level N (a+1) F → level N (b+1) G →
  ∀ i,meet1 F G i → (C F i ↔ ¬ D G i))
(both : ∀ F G, level N (a+1) F → level N (b+1) G →
  ∀ i j,meet2 F G i j → (C F i ↔ D G i) → (C F j ↔ D G j) → C F i ∧ C F j)

variables {C D : pick}

lemma pair.flip (h : pair N a b C D) : pair N b a D C :=
begin
  refine ⟨by rw nat.add_comm b; exact h.count,_,_⟩,
  { intros G F g f i q,
    have r := h.opp F G f g i ⟨q.2.1,q.1,λ j u v,q.2.2 _ v u⟩,
    refine ⟨λ s t,(r.1 t) s,_⟩, intro s, by_contra v, exact s (r.2 v) },
  { intros G F g f i j q u v,
    cases q with d q, cases q with x q, cases q with y q,
    cases q with z q, cases q with w e,
    have s := h.both F G f g i j ⟨d,y,x,w,z,λ j p q,e j q p⟩ u.symm v.symm,
    exact ⟨u.2 s.1, v.2 s.2⟩ }
end

def co (C : pick) (i : ℕ) : pick := λ F,C (ad F i)

lemma pair.lower (h : pair N (a+1) b C D) (e : N i) :
    pair (rm N i) a b (co C i) D :=
begin
  refine ⟨_,_,_⟩,
  { apply card.down _ e, have t := h.count, rw nat.succ_add at t, exact t },
  { intros F G f g j q,
    refine h.opp _ _ (f.extend e) g.incl _ ⟨or.inr q.1,q.2.1,_⟩,
    exact λ x r s,q.2.2 _ (r.resolve_left (g.1 x s).2) s },
  { intros F G f g j k q, cases q with d q, cases q with x q, cases q with y q,
    cases q with z q, cases q with w u,
    apply h.both _ _ (f.extend e) g.incl j k,
    exact ⟨d,or.inr x,y,or.inr z,w,λ t v r,u t (v.resolve_left (g.1 _ r).2) r⟩ }
end

def arrow (C : pick) (U : pointset) (i j : ℕ) := C (rm U i) j

def strict (C : pick) (U : pointset) (i j : ℕ) :=
  arrow C U i j ∧ ¬ arrow C U j i

lemma pair.cross (h : pair N a b C D) (u : level N (a+1+1) U)
  (x : U i) (y : U j) (d : i ≠ j) :
  ∃ G, level N (b+1) G ∧ (∀ t, U t → (G t ↔ t = i ∨ t = j)) ∧
     (D G i ↔ ¬ arrow C U j i) ∧ (D G j ↔ ¬ arrow C U i j) :=
begin
  let G := ad (ad (out N U) i) j,
  have g : level N (b+1) G,
  { cases b with r,
    { have t := u.2.le h.count u.1, exact false.elim (nat.not_succ_le_self (a+1) t) },
    have s : level N r (out N U),
    { refine ⟨out_inside,card.minus u.2 _ u.1⟩,
      rw [nat.succ_add,nat.succ_add], exact h.count },
    exact (s.up (u.1 _ x) (λ q,q.2 x)).up (u.1 _ y)
      (λ v,v.elim (ne.symm d) (λ q,q.2 y)) },
  have g' : ∀ t,U t → (G t ↔ t=i ∨ t=j),
  { intros t e, exact ⟨λ q,q.elim or.inr (λ r,or.inl (r.resolve_right (λ s,s.2 e))),
      λ q,q.elim (λ r,or.inr (or.inl r)) or.inl⟩ },
  refine ⟨G,g,g',_,_⟩,
  { apply h.flip.opp G _ g (u.down y),
    exact ⟨(g' _ x).2 (or.inl rfl),⟨x,d⟩,
      λ t q r,((g' t r.1).1 q).resolve_right r.2⟩ },
  { apply h.flip.opp G _ g (u.down x),
    exact ⟨(g' _ y).2 (or.inr rfl),⟨y,ne.symm d⟩,
      λ t q r,((g' t r.1).1 q).resolve_left r.2⟩ }
end

lemma iff_of_false {P Q : Prop} (x : ¬P) (y : ¬Q) : P ↔ Q :=
  ⟨λ s,false.elim (x s),λ s,false.elim (y s)⟩
lemma iff_of_true {P Q : Prop} (x : P) (y : Q) : P ↔ Q := ⟨λ _,y,λ _,x⟩

/-- The overlap rule at two positions implies two implications for arrows. -/
lemma pair.local_rule (h : pair N a b C D) (u : level N (a+1+1) U)
  (x : U i) (q : U j) (v : U y)
  (d : i ≠ j) (s : i ≠ y) (t : j ≠ y)
  (p : arrow C U i j) (r : ¬ arrow C U y j) :
  arrow C U j i ↔ arrow C U y i :=
begin
  cases h.cross u x q d with G w,
  have ov : meet2 (rm U y) G i j :=
    ⟨d,⟨x,s⟩,(w.2.1 _ x).2 (or.inl rfl),⟨q,t⟩,(w.2.1 _ q).2 (or.inr rfl),
       λ z z1 z2,(w.2.1 z z1.1).1 z2⟩,
  have neg : ¬ D G j := λ z,(w.2.2.2.1 z) p,
  have diff : ¬(arrow C U y i ↔ D G i) :=
    λ z,r (h.both _ G (u.down v) w.1 _ _ ov z (iff_of_false r neg)).2,
  exact ⟨λ z,classical.by_contradiction (λ f,diff (iff_of_false f
      (λ a,w.2.2.1.1 a z))),
     λ z,classical.by_contradiction (λ f,diff (iff_of_true z (w.2.2.1.2 f)))⟩
end

lemma pair.push (h : pair N a b C D) (u : level N (a+1+1) U)
  (v : U y) (x : U i) (q : U j) (s : i ≠ y) (t : j ≠ y)
  (p : strict C U i j) (e : arrow C U y i) : arrow C U y j :=
begin
  have d : i ≠ j := by intro d; subst j; exact p.2 p.1,
  by_contra r, exact p.2 ((h.local_rule u x q v d s t p.1 r).2 e)
end

/-- On a group of vertices missed by one row the arrows form a strict
partial order. An additional predecessor can be kept throughout the ascent. -/
lemma pair.ascent (h : pair N a b C D) (u : level N (a+1+1) U)
  (v : U y) (m : ∀ i, S i → U i ∧ i ≠ y ∧ ¬ arrow C U y i)
  (e : S z) (P : ℕ → Prop) (q : P z)
  (stable : ∀ i j,S i → S j → P i → i ≠ j → strict C U i j → P j) :
  ∃ i, S i ∧ P i ∧ ∀ j, S j → i ≠ j → ¬arrow C U i j :=
begin
  have st : ∀ i j,S i → S j → i ≠ j → arrow C U i j → strict C U i j :=
  begin
    intros i j x t d w, have r := m i x, have f := m j t,
    exact ⟨w,λ g,r.2.2 ((h.local_rule u r.1 f.1 v d r.2.1 f.2.1 w f.2.2).1 g)⟩
  end,
  have claim : ∀ L : list ℕ, ∃ i, S i ∧ P i ∧ ∀ j ∈ L, S j → i ≠ j → ¬arrow C U i j,
  { intro L, induction L with j L ih,
    { exact ⟨z,e,q,λ i r,false.elim r⟩ },
    cases ih with i r,
    by_cases cond : S j ∧ i ≠ j ∧ arrow C U i j,
    { have p := st i j r.1 cond.1 cond.2.1 cond.2.2,
      refine ⟨j,cond.1,stable i j r.1 cond.1 r.2.1 cond.2.1 p,_⟩,
      intros k w t d a,
      have neq : k ≠ i := λ f,p.2 (f ▸ a),
      have b := h.push u (m i r.1).1 (m j cond.1).1 (m k t).1
        (ne.symm cond.2.1) neq (st _ _ cond.1 t d a) p.1,
      exact r.2.2 k (w.resolve_left (ne.symm d)) t (ne.symm neq) b },
    refine ⟨i,r.1,r.2.1,_⟩, intros k w t d a, cases w with w w,
    { subst k, exact cond ⟨t,d,a⟩ }, { exact r.2.2 k w t d a } },
  cases u.2 with L E, cases claim L with i r,
  exact ⟨i,r.1,r.2.1,λ j t,r.2.2 _ ((E.2.1 j).2 (m j t).1) t⟩
end

def scarce (W M : pointset) :=
  ∀ i j,W i → W j → M i → M j → i=j

/-- A new row retaining all but one of the tested positions. -/
lemma pair.move (h : pair N a b C D) (u : level N (a+1+1) U)
  (v : U y) (m : ∀ i, S i → U i ∧ i ≠ y)
  (e : S z) (M : pointset) (sc : scarce S M)
  (at_y : ∀ i, S i → (arrow C U y i ↔ M i)) :
  ∃ w, S w ∧ ∀ j, S j → j ≠ w → (arrow C U w j ↔ M j) :=
begin
  by_cases used : ∃ i,S i ∧ M i,
  { cases used with i p,
    let W := rm S i,
    have no : ∀ j, W j → ¬M j := λ j x r,x.2 (sc j i x.1 p.1 r p.2),
    have g : ∀ j, W j → U j ∧ j ≠ y ∧ ¬arrow C U y j :=
      λ j x,⟨(m j x.1).1,(m j x.1).2,λ r,no j x ((at_y _ x.1).1 r)⟩,
    by_cases next : ∃ j,W j ∧ arrow C U i j,
    { cases next with j q,
      have stable : ∀ w r, W w → W r → arrow C U i w → w ≠ r →
          strict C U w r → arrow C U i r :=
        λ w r x t s d l,h.push u (m i p.1).1 (g w x).1 (g r t).1 x.2 t.2 l s,
      cases h.ascent u v g q.1 (arrow C U i) q.2 stable with w t,
      have wi : arrow C U w i :=
        (h.local_rule u (m i p.1).1 (g w t.1).1 v (ne.symm t.1.2) (m i p.1).2
          (g w t.1).2.1 t.2.1 (g w t.1).2.2).2 ((at_y i p.1).2 p.2),
      refine ⟨w,t.1.1,_⟩, intros r x d,
      by_cases a : r=i,
      { subst r, exact iff_of_true wi p.2 },
      { exact iff_of_false (t.2.2 _ ⟨x,a⟩ (ne.symm d)) (no _ ⟨x,a⟩) } },
    refine ⟨i,p.1,_⟩, intros r x d,
    exact iff_of_false (λ r',next ⟨r,⟨x,d⟩,r'⟩) (no _ ⟨x,d⟩) },
  have g : ∀ j, S j → U j ∧ j ≠ y ∧ ¬arrow C U y j :=
    λ j x,⟨(m j x).1,(m j x).2,λ r,used ⟨j,x,(at_y _ x).1 r⟩⟩,
  cases h.ascent u v g e (λ _,true) trivial (λ _ _ _ _ _ _ _,trivial) with w t,
  exact ⟨w,t.1,λ r x d,iff_of_false (t.2.2 _ x (ne.symm d)) (λ r',used ⟨r,x,r'⟩)⟩
end

def inter (F G : pointset) : pointset := λ x,F x ∧ G x
def fits (F G : pointset) (C D : pick) :=
  ∀ x,F x → G x → (C F x ↔ D G x)

lemma pair.meets (h : pair N a b C D) (f : level N (a+1) F)
  (g : level N (b+1) G) : ∃ z, inter F G z :=
begin
  have t : card (out N F) b := f.2.minus (by rw nat.succ_add;exact h.count) f.1,
  by_contra v,
  exact nat.not_succ_le_self b (g.2.le t (λ j q,⟨g.1 j q,λ r,v ⟨j,r,q⟩⟩))
end

lemma pair.gap (h : pair N a b C D) (f : level N (a+1) F)
  (g : level N (b+1) G) (r : fits F G C D) : ∃ y,N y ∧ ¬F y ∧ ¬G y :=
begin
  cases h.meets f g with i x,
  have t : card (out N F) b := f.2.minus (by rw nat.succ_add;exact h.count) f.1,
  by_contra v,
  have sub : inside (ad (out N F) i) G,
  { intros j q, cases q with z z,
    { rw z, exact x.2 }, { by_contra y, exact v ⟨j,z.1,z.2,y⟩ } },
  have eq := (t.up (λ q,q.2 x.1)).eq g.2 sub,
  have q : meet1 F G i,
  { refine ⟨x.1,x.2,_⟩, intros j a b, rw ←eq at b,
    exact b.resolve_right (λ s,s.2 a) },
  have a1 := h.opp _ _ f g _ q, have b1 := r i x.1 x.2,
  by_cases b2 : C F i, { exact a1.1 b2 (b1.1 b2) },
  { exact b2 (a1.2 (λ z,b2 (b1.2 z))) }
end

/-- The two local rules already control agreements on arbitrary intersections. -/
lemma pair.global_rule (h : pair N a b C D) (f : level N (a+1) F)
  (g : level N (b+1) G) (r : fits F G C D)
  (s : scarce (inter F G) (D G)) : false :=
begin
  have num : ∃ n,card (inter F G) n,
  { cases f.2 with L x, refine ⟨_,keep G L,x.1.keep G,_,rfl⟩,
    intro i, rw [kept,x.2.1], refl },
  cases num with n q,
  induction n with n ih generalizing F,
  { cases h.meets f g with z w, cases q with L x,
    cases L with j L, { exact (x.2.1 z).2 w },
    { exact nat.succ_ne_zero _ x.2.2 } },
  cases h.gap f g r with y e, cases h.meets f g with z w,
  let U := ad F y,
  have u : level N (a+1+1) U := f.up e.1 e.2.1,
  have m : ∀ i,inter F G i → U i ∧ i ≠ y :=
    λ i v,⟨or.inr v.1,λ d,e.2.1 (d ▸ v.1)⟩,
  have at_y : ∀ i, inter F G i → (arrow C U y i ↔ D G i),
  { intros i v, unfold arrow, dsimp [U], rw drop_add e.2.1, exact r _ v.1 v.2 },
  cases h.move u (or.inl rfl) m w (D G) s at_y with j p,
  have sub : ∀ i, rm U j i → G i → inter F G i :=
    λ i v a,⟨v.1.resolve_left (λ d,e.2.2 (d ▸ a)),a⟩,
  have e1 : inter (rm U j) G = rm (inter F G) j,
  { apply funext, intro i, apply propext,
    exact ⟨λ t,⟨sub _ t.1 t.2,t.1.2⟩,λ t,⟨⟨or.inr t.1.1,t.2⟩,t.1.2⟩⟩ },
  apply ih (u.down (m j p.1).1),
  { exact λ i v a,p.2 i (sub i v a) v.2 },
  { exact λ i x v a,s _ _ (sub i v.1 v.2) (sub x a.1 a.2) },
  { rw e1, exact q.down p.1 }
end

lemma pair.no_shared (h : pair N a b C D)
  (p : alone N (a+1) C i) (q : alone N (b+1) D i) : false :=
begin
  cases p with F f, cases q with G g,
  refine h.global_rule f.1 g.1 _ _,
  { intros j u v, by_cases w : j=i,
    { subst j, exact iff_of_true f.2.2.1 g.2.2.1 },
    exact iff_of_false (λ r,w (f.2.2.2 _ u r)) (λ r,w (g.2.2.2 _ v r)) },
  { exact λ x y u v i j,(g.2.2.2 _ u.2 i).trans (g.2.2.2 _ v.2 j).symm }
end

def theorem_at (n : ℕ) :=
  ∀ (N : pointset) (k l : ℕ) (C D : pick), k+l=n →
    pair N k l C D → full N (k+1) C → full N (l+1) D → false

lemma pair.small (h : pair N a b C D)
  (p : full N (a+1) C) (q : full N (b+1) D)
  (e : N i) (ih : ∀ n,n < a+b → theorem_at n) : alone N (a+1) C i :=
begin
  cases a with a,
  { let F : pointset := λ x,x=i,
    have f : level N 1 F,
    { refine ⟨λ j r,r.symm ▸ e,[i],_,_,rfl⟩,
      { simp [simple] }, { intro j, simp [F] } },
    cases p F f with z t, have eq : z=i := t.1, subst z,
    exact ⟨F,f,rfl,t.2,λ j u v,u⟩ },
  by_contra v,
  have t : a+b < a+1+b := by rw nat.succ_add;exact nat.lt_succ_self _,
  refine ih _ t _ _ _ _ _ rfl (h.lower e) _ (λ G g,q G g.incl),
  intros F f, let H := ad F i,
  have u : level N (a+1+1) H := f.extend e,
  by_contra r,
  have s : ∀ j,H j → C H j → j=i,
  { intros j w z, by_contra d, exact r ⟨j,w.resolve_left d,z⟩ },
  cases p H u with j w, have eq := s _ w.1 w.2, subst j,
  exact v ⟨H,u,or.inl rfl,w.2,s⟩
end

lemma exclusive (n : ℕ) : theorem_at n :=
begin
  induction n using nat.strong_induction_on with n ih,
  intros N k l C D s h p q, subst n,
  cases h.count.some with i e,
  apply h.no_shared (h.small p q e ih),
  exact h.flip.small q p e (by rw nat.add_comm l;exact ih)
end

theorem choices (h : pair N a b C D) :
    full N (a+1) C ↔ ¬ full N (b+1) D :=
begin
  refine ⟨λ p q,exclusive _ _ _ _ _ _ rfl h p q,_⟩,
  intro q, intros F f, by_contra v,
  apply q, intros G g, by_contra w,
  have no : ∀ i,G i → ¬D G i := λ i r z,w ⟨i,r,z⟩,
  exact h.global_rule f g (λ i r t,iff_of_false (λ z,v ⟨i,r,z⟩) (no _ t))
    (λ i j r t u z,false.elim (no _ r.2 u))
end

def short_meet (F G : pointset) :=
  (∃ i, meet1 F G i) ∨ ∃ i j, meet2 F G i j

def obstruction (N : pointset) (a b : ℕ) (C D : pick) :=
  ∃ F G, level N (a+1) F ∧ level N (b+1) G ∧ short_meet F G ∧
                    fits F G C D ∧ scarce (inter F G) (D G)

lemma conflict (u : card N (a+b+1))
  (p : full N (a+1) C) (q : full N (b+1) D) : obstruction N a b C D :=
begin
  by_contra v,
  refine (choices (show pair N a b C D, from ⟨u,_,_⟩)).1 p q,
  { intros F G f g i o,
    have diff : ¬ (C F i ↔ D G i),
    { intro m,
      refine v ⟨F,G,f,g,or.inl ⟨i,o⟩,_,_⟩,
      { intros j r s, rw o.2.2 _ r s, exact m },
      { exact λ j k r s _ _,(o.2.2 j r.1 r.2).trans (o.2.2 k s.1 s.2).symm } },
    exact ⟨λ r z,diff (iff_of_true r z),λ z,classical.by_contradiction
      (λ r,diff (iff_of_false r z))⟩ },
  { intros F G f g i j o m r,
    by_contra w, refine v ⟨F,G,f,g,or.inr ⟨i,j,o⟩,_,_⟩,
    { intros x y z, cases o.2.2.2.2.2 x y z with t t,
      { rw t, exact m }, { rw t, exact r } },
    { intros x y z t s b,
      cases o.2.2.2.2.2 x z.1 z.2 with d d;
      cases o.2.2.2.2.2 y t.1 t.2 with e e; subst x; subst y;
      try {refl}; exfalso; apply w; split; try { apply m.2; assumption }; try { apply r.2; assumption } } }
end

/- Translate the certificate to the binary VC and deletion problem. -/
open gw
def seg (n : ℕ) : pointset := λ i,i<n

lemma seg_card (n : ℕ) : card (seg n) n :=
  ⟨places n,places_simple _,λ j,mem_places,places_len _⟩

def res (x : word) (F P : pointset) := ∀ j,F j → (x j = tt ↔ P j)

def absent (A : word → Prop) (F P : pointset) := ∀ x,A x → ¬res x F P

def bans (n a : ℕ) (A : word → Prop) (C : pick) :=
  ∀ F,level (seg n) (a+1) F → absent A F (C F)

variables {A B : word → Prop} {x : word}

lemma same {u v : bool} (t : u=tt ↔ v=tt) : u=v :=
begin
  cases u; cases v,
  { refl }, { exact false.elim (by have z := t.2 rfl;cases z) },
  { exact false.elim (by have z := t.1 rfl;cases z) }, { refl }
end

lemma missing (h : bound n A a) : ∃ C, bans n a A C :=
begin
  have t : ∀ F,∃ P,level (seg n) (a+1) F → absent A F P,
  { intro F, by_cases f : level (seg n) (a+1) F,
    { cases f.2 with L e,
      have m : ¬ realizes A L,
      { intro z, have v := cap h e.1 (λ i r,f.1 _ ((e.2.1 _).1 r)) z,
        rw e.2.2 at v, exact nat.not_succ_le_self _ v },
      by_contra no,
      apply m, intro c,
      by_contra fail,
      refine no ⟨λ i,c i=tt,λ _ x r s,fail ⟨x,r,_⟩⟩,
      exact λ j q,same (s j ((e.2.1 j).1 q)) },
    { exact ⟨F,λ g,false.elim (f g)⟩ } },
  exact classical.axiom_of_choice t
end

lemma nonempty (m : bans n a A C) (z : A zero) : full (seg n) (a+1) C :=
begin
  intros F f, by_contra e, apply m F f zero z,
  exact λ j r,iff_of_false (by intro h;cases h) (λ q,e ⟨j,r,q⟩)
end

def single_edit (n : ℕ) (A : word → Prop) (x : word) (i : ℕ) :=
  i<n ∧ x i=tt ∧ ∃ y,A y ∧ y i=ff ∧ ∀ j,j<n → j≠i → y j=x j

def fragile (n : ℕ) (A B : word → Prop) :=
  ∃ x, ¬ A x ∧ ¬ B x ∧ ∀ i j,single_edit n A x i → single_edit n B x i →
       single_edit n A x j → single_edit n B x j → i=j

lemma required {P : pointset} (s : inside F (seg n)) (m : absent A F P)
    (r : res x F P) (t : single_edit n A x i) : F i ∧ P i :=
begin
  have v : F i,
  { by_contra g, cases t.2.2 with y w,
    apply m y w.1, intros j e,
    rw w.2.2 j (s _ e) (λ z,g (z ▸ e)), exact r j e },
  exact ⟨v,(r i v).1 t.2.1⟩
end

lemma merge (r : fits F G C D) : ∃ x,res x F (C F) ∧ res x G (D G) :=
begin
  let x : word := λ i,if F i ∧ C F i ∨ G i ∧ D G i then tt else ff,
  have t : ∀ i,x i=tt ↔ F i ∧ C F i ∨ G i ∧ D G i,
  { intro i,dsimp [x], by_cases v : F i ∧ C F i ∨ G i ∧ D G i,
    { rw if_pos v, exact iff_of_true rfl v },
    { rw if_neg v, exact iff_of_false (by intro h;cases h) v } },
  refine ⟨x,_,_⟩,
  { intros i u, rw t,
    exact ⟨λ s,s.elim and.right (λ p,(r _ u p.1).2 p.2),λ p,or.inl ⟨u,p⟩⟩ },
  { intros i u, rw t,
    exact ⟨λ s,s.elim (λ p,(r _ p.1 u).1 p.2) and.right,λ p,or.inr ⟨u,p⟩⟩ }
end

theorem weak_word (h : bound (a+b+1) A a) (g : bound (a+b+1) B b)
  (z : A zero) (w : B zero) : fragile (a+b+1) A B :=
begin
  cases missing h with C c, cases missing g with D d,
  cases conflict (seg_card _) (nonempty c z) (nonempty d w) with F e,
  cases e with G u, cases merge u.2.2.2.1 with x p,
  have m := c F u.1, have t := d G u.2.1,
  refine ⟨x,λ q,m x q p.1,λ q,t x q p.2,_⟩,
  intros i j x1 x2 y1 y2,
  have s := required u.2.1.1 t p.2 x2,
  have r := required u.2.1.1 t p.2 y2,
  exact u.2.2.2.2 i j ⟨(required u.1.1 m p.1 x1).1,s.1⟩
                      ⟨(required u.1.1 m p.1 y1).1,r.1⟩ s.2 r.2
end

end oc

/-- Two local rules on overlaps, a short certificate of failure, and the
common-repair obstruction at the corresponding binary VC dimensions. -/
theorem odd_choices :
  (∀ (N : oc.pointset) (a b : ℕ) (C D : oc.pick), oc.pair N a b C D →
      (oc.full N (a+1) C ↔ ¬ oc.full N (b+1) D)) ∧
  (∀ (N : oc.pointset) (a b : ℕ) (C D : oc.pick), oc.card N (a+b+1) →
      oc.full N (a+1) C → oc.full N (b+1) D → oc.obstruction N a b C D) ∧
  (∀ (a b : ℕ) (A B : gw.word → Prop), gw.bound (a+b+1) A a →
      gw.bound (a+b+1) B b → A gw.zero → B gw.zero → oc.fragile (a+b+1) A B) :=
  ⟨λ N a b C D h,oc.choices h,λ N a b C D h p q,oc.conflict h p q,
    λ a b A B h g z w,oc.weak_word h g z w⟩

end ds
