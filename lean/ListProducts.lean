/-
Compression under independent products. "bounded" allows one finite state
set for all sample sizes. "per_cap" allows a separate finite state set at
each size bound with the record and list budgets still uniform.
-/
import .ComposeLists
noncomputable theory
namespace ds
namespace records
open extend
variables {A B X Y : Type}
variables {a b d e m n w : ℕ} {f : A → X} {g : B → Y}
variables {F : list A → Prop} {G : list B → Prop}

def hereditary (F : list A → Prop) := ∀ s t,F s → part t s → F t
def independent (F : list A → Prop) (G : list B → Prop) (s : list (A × B)) :=
  F (s.map prod.fst) ∧ G (s.map prod.snd)
def restrict (F : list A → Prop) (n : ℕ) (s : list A) := F s ∧ s.length ≤ n

def bounded (f : A → X) (F : list A → Prop) (w : ℕ) :=
  ∃ d,compress f F d w
def per_cap (f : A → X) (F : list A → Prop) (w : ℕ) :=
  ∃ d,∀ n,compress f (restrict F n) d w

def least (W : ℕ → Prop) (n : ℕ) := W n ∧ ∀ t,W t → n ≤ t

lemma rect (h : hereditary F) (k : hereditary G) {s t} (u : F s) (v : G t) :
  independent F G (grid s t) :=
begin
  have p := lift_left (show part (grid s t) (grid s t),from λ x e,e),
  exact ⟨h _ _ u p.1,k _ _ v p.2⟩
end

lemma full_caps (h : bounded f F w) : per_cap f F w :=
begin
  cases h with d hd, cases hd with S hd,cases hd with C hd,cases hd with D hd,
  exact ⟨d,λ n,⟨S,C,D,hd.1,λ s hs,hd.2 s hs.1⟩⟩
end

lemma cap_bound (h : hereditary F) (k : hereditary G)
  (J : compress (joint f g) (restrict (independent F G) (n*m)) d w)
  (l : ¬compress f (restrict F n) d a)
  (r : ¬compress g (restrict G m) d b) :
  a.succ*b.succ ≤ w :=
begin
  apply transfer_bound J _ (λ t (ht : restrict G m t),ht.2) l r,
  intros s t hs ht,
  refine ⟨rect h k hs.1 ht.1,_⟩,
  rw grid_size,exact nat.mul_le_mul hs.2 ht.2
end

lemma capped_lower (h : hereditary F) (k : hereditary G)
  (l : ¬per_cap f F a) (r : ¬per_cap g G b)
  (J : per_cap (joint f g) (independent F G) w) :
  a.succ*b.succ ≤ w :=
begin
  cases J with d hd,by_contra no,
  apply l,refine ⟨d,_⟩,intro n,by_contra ln,
  apply r,refine ⟨d,_⟩,intro m,by_contra rm,
  exact no (cap_bound h k (hd (n*m)) ln rm)
end

lemma mixed_lower (h : hereditary F) (k : hereditary G)
  (l : ¬bounded f F a) (r : ¬per_cap g G b)
  (J : bounded (joint f g) (independent F G) w) :
  a.succ*b.succ ≤ w :=
begin
  cases J with d hd,by_contra no,
  apply r,refine ⟨d,_⟩,intro m,by_contra rm,
  apply no,
  exact transfer_bound hd (λ s t (hs : F s) (ht : restrict G m t),rect h k hs ht.1)
     (λ t (ht : restrict G m t),ht.2) (show ¬compress f F d a,from λ e,l ⟨d,e⟩) rm
end

lemma bounded_upper (h : bounded f F a) (k : bounded g G b) :
  bounded (joint f g) (independent F G) (a*b) :=
begin
  cases h with d hd,cases k with e he,
  exact ⟨d+e,combine hd he (λ s hs,hs)⟩
end

lemma capped_upper (h : per_cap f F a) (k : per_cap g G b) :
  per_cap (joint f g) (independent F G) (a*b) :=
begin
  cases h with d hd,cases k with e he,refine ⟨d+e,_⟩,
  intro n,apply combine (hd n) (he n),
  intros s hs, exact ⟨⟨hs.1.1,by rw list.length_map;exact hs.2⟩,
    ⟨hs.1.2,by rw list.length_map;exact hs.2⟩⟩
end

end records
end ds

namespace ds
namespace records
open extend
variables {A B X Y : Type}
variables {a b d e m n w : ℕ} {f : A → X} {g : B → Y}
variables {F : list A → Prop} {G : list B → Prop}

def turn (p : A × B) : B × A := (p.2,p.1)
lemma twice (p : A × B) : turn (turn p) = p := by cases p;refl
lemma turn_list (l : list (A × B)) : (l.map turn).map turn = l :=
begin
  induction l with p l ih, {refl},
  rw [list.map_cons,list.map_cons,twice,ih]
end

lemma reverse_order (h : bounded (joint f g) (independent F G) w) :
  bounded (joint g f) (independent G F) w :=
begin
  cases h with d hd,cases hd with S hd,cases hd with C hd,cases hd with D hd,
  let M := λ (c : S) (m : list (B × A)) (p : B × A), D c (m.map turn) (turn p),
  refine ⟨d,S,C,M,_,_⟩,
  { intros c hc m z s hs all,
    rw ← list.length_map turn s,
    apply hd.1 c hc _ (turn z),
    { exact hs.map (λ u v e, (twice u).symm.trans ((congr_arg turn e).trans (twice v))) },
    { intros p hp, cases from_map hp with v hv,rw ←hv.2,
      exact ⟨congr_arg turn (all v hv.1).1,(all v hv.1).2⟩ } },
  intros s hs,
  have ok : independent F G (s.map turn),
  { unfold independent, rw [list.map_map,list.map_map],exact ⟨hs.2,hs.1⟩ },
  cases hd.2 _ ok with c hc,cases hc with t ht,
  refine ⟨c,t.map turn,ht.1,by rw list.length_map;exact ht.2.1,_,_⟩,
  { have p := part.map turn ht.2.2.1,rw turn_list at p, exact p },
  { intros p hp,change D c ((t.map turn).map turn) (turn p),rw turn_list,exact ht.2.2.2 _ (memmap turn hp) }
end

lemma forbid {W : ℕ → Prop} (h : least W a.succ) : ¬W a :=
  λ e,nat.not_succ_le_self _ (h.2 _ e)

theorem exact_caps (h : hereditary F) (k : hereditary G)
  (l : least (per_cap f F) a.succ) (r : least (per_cap g G) b.succ) :
  least (per_cap (joint f g) (independent F G)) (a.succ*b.succ) :=
  ⟨capped_upper l.1 r.1, λ t ht,capped_lower h k (forbid l) (forbid r) ht⟩

end records
end ds
