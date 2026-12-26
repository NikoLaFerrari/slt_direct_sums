/-
All finite equality tables of dimension at most d, indexed by two
natural numbers and a finite Boolean array.
-/
import .Unions
noncomputable theory
namespace ds
open function
local attribute [instance] classical.prop_decidable
namespace matrix
variables {m n d : ℕ}

def array (n m : ℕ) := fin m → fin n → fin m → bool

def tab (t : array n m) : family := ⟨fin n,fin m → bool,fin m,t⟩

lemma finite_tab (t : array n m) : (tab t).finite :=
  ⟨listed_fin n,(listed_fin m).funspace listed_bool,listed_fin m⟩

lemma finite_arrays (n m : ℕ) : listed (array n m) :=
  (listed_fin m).funspace ((listed_fin n).funspace ((listed_fin m).funspace listed_bool))

def catalogue (d : ℕ) :=
  Σ n m : ℕ,{t : array n m // (tab t).at_most d}

def entry (i : catalogue d) := tab i.snd.snd.val

lemma count_catalogue (d : ℕ) : counted (catalogue d) :=
  counted_nat.sigma (λ n,counted_nat.sigma (λ m, ((finite_arrays n m).sub _).counted))

lemma entry_bound (i : catalogue d) : (entry i).at_most d := i.snd.snd.property

def encode (F : family) (q : fin n → F.X) (r : fin m → F.H) : array n m :=
  λ x i y, if F.val (r x) (q i) = F.val (r y) (q i) then tt else ff

lemma encode_eq (F : family) (q : fin n → F.X) (r : fin m → F.H)
  (x y : fin m) (i : fin n) :
  (tab (encode F q r)).val x i = (tab (encode F q r)).val y i ↔
  F.val (r x) (q i) = F.val (r y) (q i) :=
begin
  change encode F q r x i = encode F q r y i ↔ _, split,
  { intro e, by_contra ne, have h := congr_fun e y,
    unfold encode at h, rw [if_neg ne,if_pos rfl] at h, cases h },
  { intro e, funext z, unfold encode, rw e }
end

lemma encode_bound {F : family} (h : F.at_most d)
  (q : fin n → F.X) (r : fin m → F.H) : (tab (encode F q r)).at_most d :=
begin
  have g : simulates F (tab (encode F q r)) :=
    λ _ _ u v _ _,⟨λ i,q (u i),λ x,r (v x),λ x y i,encode_eq F q r _ _ _⟩,
  exact g.at_most h
end

end matrix

def universal (d : ℕ) : family := joined (@matrix.entry d)

lemma universal_countable (d : ℕ) : (universal d).countable :=
  joined.countable (matrix.count_catalogue d) (λ i,matrix.finite_tab _)

lemma universal_bound (k : ℕ) : (universal (k+1)).at_most (k+1) :=
  joined.bound matrix.entry_bound

end ds

namespace ds
noncomputable theory
open matrix
variables {d : ℕ} {F : family}

lemma universal_all (h : F.at_most d) : simulates (universal d) F :=
begin
  intros D R q r gd gr,
  cases gd.numbered with n hn, cases hn with u hu,
  cases gr.numbered with m hm, cases hm with v hv,
  cases classical.axiom_of_choice hu with a ha,
  cases classical.axiom_of_choice hv with b hb,
  let f := λ i,q (u i), let e := λ x,r (v x),
  let i : catalogue d := ⟨n,m,encode F f e,encode_bound h f e⟩,
  have comp : simulates (universal d) (tab (encode F f e)) :=
    joined.component (@entry d) i,
  cases comp D R a b gd gr with p w, cases w with t w,
  refine ⟨p,t,_⟩, intros x y j, apply iff.trans _ (w x y j),
  have z := encode_eq F f e (b x) (b y) (a j),
  dsimp only [f,e] at z, rw [ha,hb,hb] at z, exact z.symm
end

lemma universal_dim (k : ℕ) : (universal (k+1)).dim (k+1) :=
begin
  cases any_size (k+1) with A h, have g := bits_dim h,
  exact ⟨(universal_all g.2).shatters g.1,universal_bound k⟩
end

end ds
