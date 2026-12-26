/-
A finite sample of the right task acts as a probe. Its length is the only
cost that enters the auxiliary state used for decoding the left task.
-/
import .Receivers
noncomputable theory
namespace ds
namespace records
open extend
local attribute [instance] classical.prop_decidable
variables {A B X Y S : Type} {a b d m w : ℕ}
variables {f : A → X} {g : B → Y}
variables {R : list A → Prop} {T : list B → Prop} {U : list (A × B) → Prop}
variables {C : list S} {D : S → list (A × B) → A × B → Prop}

def interrogate (f : A → X) (a : ℕ) (D : S → list (A × B) → A × B → Prop)
  (z : S × (list A × list A)) (v : list B) (y : B) :=
   bunch f a z.2.2 ∧ ∀ x ∈ z.2.2,D z.1 (list.zip z.2.1 v) (x,y)

lemma probe (L : bounds (joint f g) w C D) (small : w < a.succ*b.succ)
  (hard : ¬compress g T d b) (E : list A) :
  ∃ t,T t ∧ ∀ c ∈ C,∀ r : list A,r.length ≤ d → part r E →
    ∀ v : list B,v.length ≤ d → part v t →
    width f a (λ x, x ∈ E ∧ ∀ y ∈ t,D c (list.zip r v) (x,y)) :=
begin
  let Q := grid C (grid (words E d) (words E E.length)),
  have valid : bounds g b Q (interrogate f a D),
  { intros z hz v y s hs all, by_cases ok : bunch f a z.2.2,
    { apply no_box (L z.1 (points hz).1 (list.zip z.2.1 v)) small ok y s hs,
      exact λ u e,⟨(all u e).1,(all u e).2.2⟩ },
    { cases s with p s, { exact nat.zero_le _ },
      exact false.elim (ok (all p (or.inl rfl)).2.1) } },
  have fail : ∃ t,T t ∧ ¬serves d Q (interrogate f a D) t,
  { by_contra ng, apply hard,
    refine ⟨_,Q,interrogate f a D,valid,_⟩,
    intros t h,by_contra no,exact ng ⟨t,h,no⟩ },
  cases fail with t ht,
  refine ⟨t,ht.1,_⟩,
  intros c hc r rd re v vd vt x s hs all, by_contra no,
  have box : bunch f a s := ⟨hs,lt_of_not_ge no,x,λ u hu,(all u hu).1⟩,
  have se : part s E := λ u hu,(all u hu).2.1,
  apply ht.2,
  refine ⟨(c,(r,s)),v,inside hc (inside (has_word rd re) (has_word (hs.le se) se)),vd,vt,_⟩,
  intros y hy, exact ⟨box,λ u hu,(all u hu).2.2 _ hy⟩
end

lemma lift_left {s : list A} {t : list B} {l : list (A × B)}
  (h : part l (grid s t)) : part (l.map prod.fst) s ∧ part (l.map prod.snd) t :=
begin
  split,
  { intros x hx, cases from_map hx with p hp, rw ←hp.2, exact (points (h _ hp.1)).1 },
  { intros y hy, cases from_map hy with p hp, rw ←hp.2, exact (points (h _ hp.1)).2 }
end

end records
end ds

namespace ds
namespace records
open extend
local attribute [instance] classical.prop_decidable
variables {A B X Y S : Type} {a b d m w : ℕ}
variables {f : A → X} {g : B → Y}
variables {R : list A → Prop} {T : list B → Prop} {U : list (A × B) → Prop}
variables {C : list S} {D : S → list (A × B) → A × B → Prop}

def trim (f : A → X) (a : ℕ) (Z : A → Prop) (x : A) :=
  width f a Z ∧ Z x

lemma trimmed (f : A → X) (a : ℕ) (Z : A → Prop) : width f a (trim f a Z) :=
begin
  intros x s hs all, cases s with p s, {exact nat.zero_le _},
  apply (all p (or.inl rfl)).2.1 x _ hs, exact λ u e,⟨(all u e).1,(all u e).2.2⟩
end

theorem transfer (L : works (joint f g) U d w C D)
  (rect : ∀ s t,R s → T t → U (grid s t))
  (cap : ∀ t,T t → list.length t ≤ m)
  (small : w < a.succ*b.succ) (hard : ¬compress g T d b) :
  compress f R d a :=
begin
  apply compact (grid C (codes m d)), intro E,
  cases probe L.1 small hard E with t ht,
  let survivors := λ (c : S) (r : list A) (v : list B) x,
      x ∈ E ∧ ∀ y ∈ t,D c (list.zip r v) (x,y),
  let F := λ (z : S × list ℕ) (r : list A),
    trim f a (survivors z.1 r (readback t z.2)),
  refine ⟨F,λ c hc r,trimmed _ _ _,_⟩,intros s hs,
  cases L.2 _ (rect s t hs.1 ht.1) with c hc, cases hc with u hu,
  have parts := lift_left hu.2.2.1,
  have rd : (u.map prod.fst).length ≤ d := by rw list.length_map;exact hu.2.1,
  have vd : (u.map prod.snd).length ≤ d := by rw list.length_map;exact hu.2.1,
  cases send (cap t ht.1) vd parts.2 with z hz,
  refine ⟨(c,z),u.map prod.fst,inside hu.1 hz.1,rd,parts.1,_⟩,
  intros x hx, change trim f a (survivors c _ (readback t z)) x,
  rw hz.2,
  refine ⟨ht.2 c hu.1 _ rd (parts.1.trans hs.2) _ vd parts.2, hs.2 _ hx,_⟩,
  intros y hy, rw unzip, exact hu.2.2.2 _ (inside hx hy)
end

theorem transfer_bound (h : compress (joint f g) U d w)
  (rect : ∀ s t,R s → T t → U (grid s t))
  (cap : ∀ t,T t → list.length t ≤ m)
  (left : ¬compress f R d a) (right : ¬compress g T d b) :
  a.succ*b.succ ≤ w :=
begin
  cases h with S h, cases h with C h, cases h with D h,
  by_contra ng,
  exact left (transfer h rect cap (lt_of_not_ge ng) right)
end

end records
end ds
