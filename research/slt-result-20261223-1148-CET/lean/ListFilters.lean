/-
Extracting finite word sets from a family of compression schemes.
Admissible samples can be arbitrary lists of records. A decoder
restriction is any downward closed property of the output relation.
-/
import .ListProducts
noncomputable theory
namespace ds
namespace records
namespace filters
open extend
local attribute [instance] classical.prop_decidable
variables {A B X Y J : Type} {R : list A → Prop} {T : list B → Prop}
          {p q : (A → Prop) → Prop} {w : ℕ}

def stable (p : (A → Prop) → Prop) :=
  ∀ C D : A → Prop, (∀ a,C a → D a) → p D → p C

def scheme (R : list A → Prop) (p : (A → Prop) → Prop) :=
  ∃ (d : ℕ) (S : Type) (C : list S) (D : S → list A → A → Prop),
   (∀ c ∈ C,∀ m,p (D c m)) ∧ ∀ s,R s → serves d C D s

lemma scheme.map (h : scheme R p) (e : ∀ D,p D → q D) : scheme R q :=
begin
  cases h with d h,cases h with S h,cases h with C h,cases h with D h,
  exact ⟨d,S,C,D,λ c hc m,e _ (h.1 c hc m),h.2⟩
end

lemma trivial_scheme (R : list A → Prop) : scheme R (λ _,true) :=
begin
  let D := λ (_ : unit) (_ : list A) (_ : A),true,
  exact ⟨0,unit,[()],D,λ _ _ _,trivial,
    λ s hs,⟨(),[],or.inl rfl,nat.le_refl _,λ _ h,false.elim h,λ _ _,trivial⟩⟩
end

lemma meet (l : scheme R p) (r : scheme R q) (lp : stable p) (rq : stable q) :
  scheme R (λ D,p D ∧ q D) :=
begin
  cases l with d L,cases L with S L,cases L with C L,cases L with D L,
  cases r with e M,cases M with V M,cases M with P M,cases M with Q M,
  let N := grid (grid C P) (labels (d+1)),
  let G := λ (u : (S × V) × ℕ) (l : list A) (z : A),
      D u.1.1 (l.take u.2) z ∧ Q u.1.2 (l.drop u.2) z,
  refine ⟨d+e,_,N,G,_,_⟩,
  { intros u hu m, have h := points (points hu).1,
    exact ⟨lp (G u m) _ (λ _ hx,hx.1) (L.1 _ h.1 (m.take u.2)),
           rq (G u m) _ (λ _ hx,hx.2) (M.1 _ h.2 (m.drop u.2))⟩ },
  intros s hs,
  cases L.2 s hs with c hc,cases hc with a ha,
  cases M.2 s hs with v hv,cases hv with b hb,
  refine ⟨((c,v),a.length),a ++ b,inside (inside ha.1 hb.1) (name_length ha.2.1),_,_,_⟩,
  { rw list.length_append,exact nat.add_le_add ha.2.1 hb.2.1 },
  { intros u hu,rw list.mem_append at hu,exact or.elim hu (ha.2.2.1 u) (hb.2.2.1 u) },
  { intros u hu, change D c ((a ++ b).take a.length) u ∧ Q v ((a ++ b).drop a.length) u,
    rw [(recover a b).1,(recover a b).2],exact ⟨ha.2.2.2 u hu,hb.2.2.2 u hu⟩ }
end

lemma all_at_once (fin : listed J) (rules : J → (A → Prop) → Prop)
  (h : ∀ j,scheme R (rules j)) (down : ∀ j,stable (rules j)) :
  scheme R (λ C,∀ j,rules j C) :=
begin
  have aux : ∀ s : list J,scheme R (λ C,∀ j ∈ s,rules j C),
  { intro s,induction s with i s ih,
    { exact (trivial_scheme R).map (λ C _ j hj,false.elim hj) },
    have small : stable (λ C,∀ j ∈ s,rules j C) :=
      λ C D sub hD j hj,down j _ _ sub (hD j hj),
    apply (meet (h i) ih (down i) small).map,
    intros D hd j hj,cases hj with e e,
    { subst j,exact hd.1 },{ exact hd.2 j e } },
  cases fin with s hs, exact (aux s).map (λ D hD j,hD j (hs j))
end

lemma enough (m : ℕ) (D : A → Prop) :
  (∃ l : list A,l.length ≤ m ∧ ∀ a,D a → a ∈ l) ∨
  (∃ l : list A,simple l ∧ l.length = m+1 ∧ ∀ a ∈ l,D a) :=
begin
  have more : ∀ l : list A, (∀ a,D a → a ∈ l) ∨ ∃ a,D a ∧ a ∉ l,
  { intro l, by_cases ok : ∀ a,D a → a ∈ l,
    { exact or.inl ok },right,by_contra no,apply ok,intros a ha,
    by_contra hn,exact no ⟨a,ha,hn⟩ },
  induction m with m ih,
  { cases more [] with h h, { exact or.inl ⟨[],nat.le_refl _,h⟩ },
    cases h with a ha,right,refine ⟨[a],⟨ha.2,trivial⟩,rfl,_⟩,
    intros u hu,cases hu with e e,{ subst u,exact ha.1 },{ cases e } },
  cases ih with h h,
  { cases h with l hl,exact or.inl ⟨l,le_trans hl.1 (nat.le_succ _),hl.2⟩ },
  cases h with l hl,cases more l with p p,
  { exact or.inl ⟨l,le_of_eq hl.2.1,p⟩ },
  cases p with a ha,right,refine ⟨a :: l,⟨ha.2,hl.1⟩,congr_arg nat.succ hl.2.1,_⟩,
  intros u hu,cases hu with e e,{ subst u,exact ha.1 },{ exact hl.2.2 u e }
end

variables {f : A → X} {g : B → Y} {r : A → B}

def projection (f : A → X) (r : A → B) (w : ℕ) (D : A → Prop) :=
  ∀ x,∃ l : list B,l.length ≤ w ∧ ∀ a,f a = x → D a → r a ∈ l

lemma proj_down (f : A → X) (r : A → B) (w : ℕ) : stable (projection f r w) :=
begin
  intros C D sub h x,cases h x with l hl,
  exact ⟨l,hl.1,λ a e ha,hl.2 _ e (sub _ ha)⟩
end

lemma project (Q : X → Y) (inputs : ∀ a,g (r a) = Q (f a))
  (real : ∀ s,R s → T (s.map r)) (h : bounded g T w) :
  scheme R (projection f r w) :=
begin
  cases h with d h,cases h with S h,cases h with C h,cases h with D h,
  let N := λ (c : S) (m : list A) (a : A),D c (m.map r) (r a),
  refine ⟨d,S,C,N,_,_⟩,
  { intros c hc m x,
    cases enough w (λ b,g b = Q x ∧ D c (m.map r) b) with few many,
    { cases few with l hl,exact ⟨l,hl.1,λ a e ha,
        hl.2 _ ⟨(inputs a).trans (congr_arg Q e),ha⟩⟩ },
    { cases many with l hl,
      have lt := h.1 _ hc _ (Q x) l hl.1 hl.2.2,rw hl.2.1 at lt,
      exact false.elim (nat.not_succ_le_self w lt) } },
  { intros s hs,cases h.2 _ (real s hs) with c hc,cases hc with m hm,
    cases lifted hm.2.2.1 with t ht,
    have len := hm.2.1,rw [←ht.2,list.length_map] at len,
    refine ⟨c,t,hm.1,len,ht.1,_⟩,intros a ha,
    change D c (t.map r) (r a),rw ht.2,exact hm.2.2.2 _ (memmap r ha) }
end

lemma large_cell (h : scheme R p) (no : ¬bounded f R w) :
  ∃ (D : A → Prop) (x : X) (l : list A), p D ∧ simple l ∧
     l.length = w+1 ∧ ∀ a ∈ l,f a = x ∧ D a :=
begin
  cases h with d h,cases h with S h,cases h with C h,cases h with D h,
  by_contra bad,apply no,refine ⟨d,S,C,D,_,h.2⟩,
  intros c hc m x s hs data,
  cases enough w (λ a,f a = x ∧ D c m a) with few many,
  { cases few with t ht,exact le_trans (hs.le (λ a ha,ht.2 a (data a ha))) ht.1 },
  { cases many with l hl, exact false.elim (bad ⟨D c m,x,l,h.1 _ hc _,hl⟩) }
end

/-- A common set of records, all over one input, with every given
projection simultaneously bounded. It is enough for the tasks to be
connected by record maps commuting with input maps. -/
theorem simultaneous {U V : J → Type} (jfin : listed J)
  (r : Π j,A → U j) (g : Π j,U j → V j) (Q : Π j,X → V j)
  (T : Π j,list (U j) → Prop) (b : J → ℕ)
  (inputs : ∀ j a,g j (r j a) = Q j (f a))
  (real : ∀ j s,R s → T j (s.map (r j))) (h : ∀ j,bounded (g j) (T j) (b j))
  (no : ¬bounded f R w) :
  ∃ l : list A, simple l ∧ l.length = w+1 ∧
     ∀ j,∃ t : list (U j),t.length ≤ b j ∧ ∀ a ∈ l,r j a ∈ t :=
begin
  have H := all_at_once jfin (λ j,projection f (r j) (b j))
    (λ j,project (Q j) (inputs j) (real j) (h j)) (λ j,proj_down f _ _),
  cases large_cell H no with D hp,cases hp with x hp,cases hp with l hl,
  refine ⟨l,hl.2.1,hl.2.2.1,_⟩,intro j,cases hl.1 j x with t ht,
  exact ⟨t,ht.1,λ a ha,ht.2 a (hl.2.2.2 _ ha).1 (hl.2.2.2 _ ha).2⟩
end

end filters
end records
end ds
