/-
Finite lists for actual-record compression. A record is an element of A,
with input given by a map A → X. A list is allowed to repeat a record.
-/
import .Cofinal
noncomputable theory
namespace ds
namespace records
open extend
local attribute [instance] classical.prop_decidable

variables {A B X Y : Type}
def grid (s : list A) (t : list B) := s.bind (λ a,t.map (prod.mk a))

lemma inside {a : A} {b : B} {s : list A} {t : list B} (h : a ∈ s) (k : b ∈ t) :
  (a,b) ∈ grid s t := membind (λ a,t.map (prod.mk a)) h (memmap (prod.mk a) k)

lemma points {p : A × B} {s : list A} {t : list B} (h : p ∈ grid s t) :
  p.1 ∈ s ∧ p.2 ∈ t :=
begin
  cases from_bind h with a ha, cases from_map ha.2 with b hb,
  rw ←hb.2, exact ⟨ha.1,hb.1⟩
end

lemma grid_size (s : list A) (t : list B) : (grid s t).length = s.length * t.length :=
begin
  unfold grid, induction s with a s ih,
  { exact (nat.zero_mul t.length).symm },
  { rw [list.cons_bind,list.length_append,ih,list.length_map,list.length_cons,
      nat.succ_mul,nat.add_comm] }
end

lemma grid_simple {s : list A} {t : list B} (h : simple s) (k : simple t) :
  simple (grid s t) :=
begin
  unfold grid, induction s with a s ih,
  { exact trivial },
  { rw simple at h, rw list.cons_bind,
    apply (k.map (show function.injective (prod.mk a : B → A × B),
        from λ b c e,congr_arg prod.snd e)).append (ih h.2),
    intros p e m, cases from_map e with b hb,
    have q : p.1 ∈ s := (points m).1,
    rw ←hb.2 at q, exact h.1 q }
end

lemma compact_list (s : list A) :
  ∃ t,simple t ∧ part s t ∧ part t s :=
begin
  induction s with a s ih,
  { exact ⟨[],trivial,λ x h,h,λ x h,h⟩ },
  { cases ih with t ht, by_cases ha : a ∈ t,
    { refine ⟨t,ht.1,_,λ x e,or.inr (ht.2.2 x e)⟩,
      intros x e, cases e with e e,
      { subst x,exact ha },{ exact ht.2.1 _ e } },
    { refine ⟨a :: t,⟨ha,ht.1⟩,_,_⟩,
      { intros x e, exact or.imp id (ht.2.1 x) e },
      { intros x e, exact or.imp id (ht.2.2 x) e } } }
end

def width (f : A → X) (w : ℕ) (D : A → Prop) : Prop :=
  ∀ (x : X) (s : list A),simple s → (∀ a ∈ s,f a = x ∧ D a) → s.length ≤ w

lemma width.prod {f : A → X} {g : B → Y} {a b : ℕ} {R : A → Prop} {S : B → Prop}
  (h : width f a R) (k : width g b S) :
  width (λ p : A × B,(f p.1,g p.2)) (a*b) (λ p,R p.1 ∧ S p.2) :=
begin
  intros z l hl core,
  cases compact_list (l.map prod.fst) with s hs,
  cases compact_list (l.map prod.snd) with t ht,
  have sx : s.length ≤ a,
  { apply h z.1 _ hs.1, intros u e,
    cases from_map (hs.2.2 u e) with p hp, rw ←hp.2,
    exact ⟨congr_arg prod.fst (core p hp.1).1,(core p hp.1).2.1⟩ },
  have ty : t.length ≤ b,
  { apply k z.2 _ ht.1, intros u e,
    cases from_map (ht.2.2 u e) with p hp, rw ←hp.2,
    exact ⟨congr_arg prod.snd (core p hp.1).1,(core p hp.1).2.2⟩ },
  apply le_trans _ (nat.mul_le_mul sx ty), rw ←grid_size,
  apply hl.le, intros p e, cases p with u v,
  exact inside (hs.2.1 _ (memmap prod.fst e)) (ht.2.1 _ (memmap prod.snd e))
end

end records
end ds

namespace ds
namespace records
open extend
local attribute [instance] classical.prop_decidable
variables {A B X Y : Type} {a b d w : ℕ}

def joint (f : A → X) (g : B → Y) : A × B → X × Y :=
  λ p,(f p.1,g p.2)
def bunch (f : A → X) (a : ℕ) (s : list A) :=
  simple s ∧ a < s.length ∧ ∃ x,∀ u ∈ s,f u = x

lemma no_box {f : A → X} {g : B → Y} {D : A × B → Prop} {s : list A}
  (bound : width (joint f g) w D) (ltw : w < a.succ*b.succ) (many : bunch f a s) :
  width g b (λ v,∀ u ∈ s,D (u,v)) :=
begin
  intros y t ht all, by_contra ng,
  have hb : b < t.length := lt_of_not_ge ng,
  cases many.2.2 with x hx,
  have cap : (grid s t).length ≤ w,
  { apply bound (x,y) _ (grid_simple many.1 ht), intros p e, cases p with u v,
    have h := points e, have hv := all v h.2,
    exact ⟨by simp [joint,hx u h.1,hv.1],hv.2 _ h.1⟩ },
  rw grid_size at cap,
  exact (not_le_of_gt ltw) (le_trans (nat.mul_le_mul many.2.1 hb) cap)
end

def words (s : list A) : ℕ → list (list A)
| 0 := [[]]
| (n+1) := [] :: s.bind (λ a,(words n).map (list.cons a))

lemma has_word {s t : list A} (len : t.length ≤ d) (sub : part t s) :
  t ∈ words s d :=
begin
  induction d with d ih generalizing t,
  { cases t with a t, { exact or.inl rfl }, { exact false.elim (nat.not_succ_le_zero _ len) } },
  { cases t with a t,
    { exact or.inl rfl },
    { rw words, right,
      have ht := ih (nat.le_of_succ_le_succ len) (λ b e,sub _ (or.inr e)),
      exact membind _ (sub a (or.inl rfl)) (memmap (list.cons a) ht) } }
end

lemma unzip (l : list (A × B)) : list.zip (l.map prod.fst) (l.map prod.snd) = l :=
begin
  induction l with p l ih,
  { refl },
  { cases p with a b, exact congr_arg (list.cons (a,b)) ih }
end


end records
end ds

namespace ds
namespace records
open extend
variables {A : Type} {d m : ℕ}

def labels : ℕ → list ℕ
| 0 := []
| (n+1) := 0 :: (labels n).map nat.succ

def retrieve : list A → ℕ → list A
| [] _ := []
| (a :: t) 0 := [a]
| (a :: t) (i+1) := retrieve t i

lemma name {a : A} {t : list A} (len : t.length ≤ m) (h : a ∈ t) :
  ∃ i,i ∈ labels m ∧ retrieve t i = [a] :=
begin
  induction m with m ih generalizing t,
  { cases t, { cases h }, { exact false.elim (nat.not_succ_le_zero _ len) } },
  { cases t with b t, { cases h }, cases h with e e,
    { subst b, exact ⟨0,or.inl rfl,rfl⟩ },
    { cases ih (nat.le_of_succ_le_succ len) e with i hi,
      exact ⟨i.succ,or.inr (memmap nat.succ hi.1),hi.2⟩ } }
end

def readback (t : list A) (l : list ℕ) := l.bind (retrieve t)
def codes (m d : ℕ) := words (labels m) d

lemma send {t s : list A} (len : t.length ≤ m) (hd : s.length ≤ d) (sub : part s t) :
  ∃ l,l ∈ codes m d ∧ readback t l = s :=
begin
  have aux : ∀ u,part u t →
    ∃ l : list ℕ,l.length = u.length ∧ part l (labels m) ∧ readback t l = u,
  { intro u, induction u with a u ih,
    { exact λ _,⟨[],rfl,λ _ h,false.elim h,rfl⟩ },
    { intro h, cases name len (h a (or.inl rfl)) with i hi,
      cases ih (λ b e,h b (or.inr e)) with l hl,
      refine ⟨i :: l,congr_arg nat.succ hl.1,_,_⟩,
      { intros j e, cases e with e e, { subst j,exact hi.1 }, { exact hl.2.1 _ e } },
      { unfold readback, rw [list.cons_bind,hi.2],
        change a :: readback t l = a :: u, rw hl.2.2 } } },
  cases aux s sub with l hl,
  exact ⟨l,has_word (le_trans (le_of_eq hl.1) hd) hl.2.1,hl.2.2⟩
end

lemma readback_part (t : list A) (l : list ℕ) : part (readback t l) t :=
begin
  intros a h, cases from_bind h with i e,
  have aux : ∀ (u : list A) (j : ℕ),a ∈ retrieve u j → a ∈ u,
  { intro u,induction u with b u ih,
    { intros j hj,exact hj },
    { intro j,cases j with j,
      { intro ha, cases ha with ha ha,{exact or.inl ha},{cases ha} },
      { intro ha,exact or.inr (ih j ha) } } },
  exact aux _ _ e.2
end

end records
end ds
