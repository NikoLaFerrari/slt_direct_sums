/-
An everywhere-identifying class and a class with a constant anchor on
the same domain and label set. Only the number of names changes below.
-/
import .ProfileBlanks

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve
open symbol

variables {H K X Y U V : Type} {T : H → X → Y} {S : K → U → V} {n : ℕ} {a L : ℝ}

def everywhere (e : H ↪ Y) (h : H) (_ : bool) := e h
def anchored (e : H ↪ Y) (b h : H) (x : bool) := if x then e h else e b

/-- T has at least two concepts and no agreement, S has an agreeing pair. -/
def opposite (T : H → X → Y) (S : K → U → V) :=
   (∃ x,changes T x) ∧ (∀ x,identifying T x) ∧ ¬∀ z,identifying S z

def close_at (T : H → X → Y) (S : K → U → V) (n : ℕ) (d : ℝ) :=
   ∃ u v,value T n u ∧ value S n v ∧ |v-u| ≤ d

def profiles (T : H → X → Y) (S : K → U → V) (d : ℝ) :=
   ∀ n : ℕ,1≤n → close_at T S n d

def augmented (T : H → X → Y) (S : K → U → V) (d : ℝ) :=
   profiles T S d ∧ close_at (tensor T) (tensor S) 1 d

lemma input_unique (e : H ↪ Y) : ∀ x,identifying (everywhere e) x :=
λ x i j h,congr_arg (everywhere e) (e.injective h)

lemma distinct_names (e : H ↪ Y) : function.injective (everywhere e) :=
λ i j h, by have h' := congr_fun h tt; exact e.injective h'

lemma anchor_names (e : H ↪ Y) (b : H) : function.injective (anchored e b) :=
λ i j h, by have h' := congr_fun h tt; exact e.injective h'

lemma switches [nontrivial H] (e : H ↪ Y) (b : H) : tracks (anchored e b) :=
begin
  obtain ⟨i,j,h⟩ := exists_pair_ne H,
  have no : ¬changes (anchored e b) ff := by rintro ⟨k,l,ne⟩;exact ne rfl,
  refine ⟨_,⟨ff,no⟩,tt,i,j,λ a,h (e.injective a)⟩,
  intro x,cases x,
  { intro f,exact (no f).elim },
  { exact λ _ k l ne,congr_arg (anchored e b) (e.injective ne) }
end

lemma name_change [nontrivial H] (e : H ↪ Y) : ∃ x,changes (everywhere e) x :=
begin
  obtain ⟨i,j,h⟩ := exists_pair_ne H,exact ⟨tt,i,j,λ a,h (e.injective a)⟩
end

lemma cross [nontrivial H] (e : H ↪ Y) (b : H) : opposite (everywhere e) (anchored e b) :=
⟨name_change e,input_unique e,not_all (switches e b)⟩

lemma restrict_anchor (e : H ↪ Y) (b : H) (h : feasible (anchored e b) n L) :
    feasible (everywhere e) n L :=
begin
  obtain ⟨F,hF⟩ := h,
  refine ⟨λ s _,F (λ i,(tt,(s i).2)) tt,_⟩,
  intros I f p z hp i,
  exact hF I f p (λ j,(tt,(z j).2)) hp i
end

lemma sample_price [nonempty H] (ns : ∃ x,changes T x) (n : ℕ) : ∃ w,value T n w :=
by rw [value_eq];exact risk_exists T ns n

lemma coincident {d : ℝ} (hd : 0≤d) (h : same_value T S n) : close_at T S n d :=
begin
  obtain ⟨u,h,g⟩ := h,exact ⟨u,u,h,g,by rwa [sub_self,abs_zero]⟩
end

end curve
end agnostic
end ds_audit
