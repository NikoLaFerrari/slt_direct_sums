/-
Word witnesses for widths of arbitrary finite products. A record,
input type and admissibility predicate are specified per position.
A restricted record keeps exactly the entries on the specified positions.
-/
import .ListFilters
import .HiddenCount
noncomputable theory
namespace ds
namespace profile
open records records.filters
local attribute [instance] classical.prop_decidable

variables {I : Type} {A X : I → Type} {w : ℕ}

lemma finite_subsets (h : listed I) : listed (I → Prop) :=
begin
  have lp : listed Prop,
  { refine ⟨[true,false],_⟩,intro p,by_cases hp : p,
    { exact or.inl (propext ⟨λ _,trivial,λ _,hp⟩) },
    { exact or.inr (or.inl (propext ⟨hp,λ hf,false.elim hf⟩)) } },
  exact h.funspace lp
end

def subtuple (A : I → Type) (P : I → Prop) := Π j : {i // P i},A j.val
def take_on (P : I → Prop) (a : Π i,A i) : subtuple A P := λ j,a j.val
def at_record (i : I) (a : Π i,A i) : A i := a i
def task (T : Π i,list (A i) → Prop) (s : list (Π i,A i)) :=
  ∀ i,T i (s.map (at_record i))
def query (f : Π i,A i → X i) (a : Π i,A i) := λ i,f i (a i)
def subtask (T : Π i,list (A i) → Prop) (P : I → Prop) (s : list (subtuple A P)) :=
  ∀ j : {i // P i},T j.val (s.map (λ a,a j))
def subquery (f : Π i,A i → X i) (P : I → Prop) (a : subtuple A P) :
  subtuple X P := λ j,f j.val (a j)

def within (L : list (I → ℕ)) (P : I → Prop) (m : ℕ) :=
  ∃ t : list (I → ℕ),t.length ≤ m ∧ ∀ v ∈ L,marks.mask P v ∈ t

def witness (b : (I → Prop) → ℕ) (n : ℕ) (L : list (I → ℕ)) :=
  simple L ∧ L.length = n ∧
  (∀ v : I → ℕ,v ∈ L → ∀ i,v i < b (λ j,j = i)) ∧ ∀ P,within L P (b P)

variables {T : Π i,list (A i) → Prop} {f : Π i,A i → X i}
          {b : (I → Prop) → ℕ}

lemma subreal (P : I → Prop) (s : list (Π i,A i)) (hs : task T s) :
  subtask T P (s.map (take_on P)) :=
begin
  intro j, rw list.map_map,exact hs _
end

lemma many_records (fin : listed I)
  (upper : ∀ P,bounded (subquery f P) (subtask T P) (b P))
  (no : ¬bounded (query f) (task T) w) :
  ∃ l : list (Π i,A i),simple l ∧ l.length = w+1 ∧
     ∀ P,∃ t : list (subtuple A P),t.length ≤ b P ∧ ∀ a ∈ l,take_on P a ∈ t :=
begin
  exact @simultaneous _ _ _ (task T) w (query f) (subtuple A) (subtuple X)
    (finite_subsets fin) take_on (subquery f) take_on (subtask T) b
    (λ P a,rfl) (λ P s,subreal P s) upper no
end

lemma label_lt {k n : ℕ} (h : k ∈ labels n) : k < n :=
begin
  induction n with n ih generalizing k,
  { cases h },cases h with e e,
  { subst k,exact nat.succ_pos _ },
  { cases from_map e with i hi, rw ←hi.2,exact nat.succ_lt_succ (ih hi.1) }
end

lemma name_in_list {B : Type} (t : list B) :
  ∃ u : B → ℕ,(∀ v ∈ t,u v < t.length) ∧ ∀ a ∈ t,∀ b ∈ t,u a = u b → a = b :=
begin
  have aux : ∀ a : B,∃ i : ℕ,a ∈ t → i < t.length ∧ retrieve t i = [a],
  { intro a,by_cases ha : a ∈ t,
    { cases name (nat.le_refl _) ha with i hi, exact ⟨i,λ _,⟨label_lt hi.1,hi.2⟩⟩ },
    { exact ⟨0,λ e,false.elim (ha e)⟩ } },
  cases classical.axiom_of_choice aux with u hu,
  refine ⟨u,λ a ha,(hu a ha).1,_⟩,intros a ha b hb eq,
  have e : [a] = [b] := (hu a ha).2.symm.trans
    ((congr_arg (retrieve t) eq).trans (hu b hb).2),
  exact (list.cons.inj e).1
end

def names (c : Π i,A i → ℕ) (a : Π i,A i) (i : I) := c i (a i)
def names_on (c : Π i,A i → ℕ) (P : I → Prop) (a : subtuple A P) (i : I) :=
  if h : P i then c i (a ⟨i,h⟩) else 0

lemma names_mask (c : Π i,A i → ℕ) (P : I → Prop) (a : Π i,A i) :
  names_on c P (take_on P a) = marks.mask P (names c a) :=
begin
  funext i, unfold names_on,by_cases hi : P i,
  { rw [dif_pos hi,marks.mask_at hi],refl },
  { rw [dif_neg hi,marks.mask_else hi] }
end

def limited (b : (I → Prop) → ℕ) (l : list (Π i,A i)) :=
  ∀ P,∃ t : list (subtuple A P),t.length ≤ b P ∧ ∀ a ∈ l,take_on P a ∈ t

lemma one_alphabet {l : list (Π i,A i)} (h : limited b l) (i : I) :
  ∃ c : A i → ℕ, (∀ a : Π j,A j,a ∈ l → c (a i) < b (λ j,j = i)) ∧
  ∀ a d : Π j,A j,a ∈ l → d ∈ l → c (a i) = c (d i) → a i = d i :=
begin
  cases h (λ j,j = i) with t ht,
  let r := λ a : subtuple A (λ j,j = i),a ⟨i,rfl⟩,
  have ok : ∀ a : Π i,A i, a ∈ l → a i ∈ t.map r :=
    λ a ha,memmap r (ht.2 a ha),
  cases name_in_list (t.map r) with u hu,
  have len : (t.map r).length ≤ b (λ j,j = i) :=
    by rw list.length_map;exact ht.1,
  exact ⟨u,λ a ha,lt_of_lt_of_le (hu.1 _ (ok a ha)) len,
           λ a d ha hd,hu.2 _ (ok a ha) _ (ok d hd)⟩
end

lemma to_words {l : list (Π i,A i)} (sl : simple l) (h : limited b l) :
  ∃ L,witness b l.length L :=
begin
  cases classical.axiom_of_choice (one_alphabet h) with c hc,
  refine ⟨l.map (names c),sl.map_on _,list.length_map _ _,_,_⟩,
  { intros a ha d hd e,funext i,exact (hc i).2 a d ha hd (congr_fun e i) },
  { intros v hv i,cases from_map hv with a ha,rw ←ha.2,exact (hc i).1 a ha.1 },
  { intro P,cases h P with t ht,
    refine ⟨t.map (names_on c P),by rw list.length_map;exact ht.1,_⟩,
    intros v hv,cases from_map hv with a ha,rw [←ha.2,←names_mask],
    exact memmap _ (ht.2 a ha.1) }
end

theorem word_bound (fin : listed I)
  (upper : ∀ P,bounded (subquery f P) (subtask T P) (b P))
  (no : ¬bounded (query f) (task T) w) :
  ∃ L,witness b (w+1) L :=
begin
  cases many_records fin upper no with l hl, rw ←hl.2.1,exact to_words hl.1 hl.2.2
end

end profile
end ds
