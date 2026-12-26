/-
Countability is witnessed by an injection into the natural numbers.
Only finite tabulations and countable dependent sums will be needed.
-/
import .Many
noncomputable theory
namespace ds
open function
variables {A B : Type} {X : A → Type}

def counted (A : Type) := ∃ f : A → ℕ, injective f

def pair_no (x y : ℕ) := (x+y)*(x+y)+y

lemma pair_no_lt {x y u v : ℕ} (h : x+y < u+v) : pair_no x y < pair_no u v :=
begin
  have one : (x+y)*(x+y)+y < (x+y+1)*(x+y+1),
  { rw [nat.mul_succ,nat.succ_mul],
    apply nat.lt_of_le_of_lt (nat.add_le_add_left (nat.le_add_left y x) _),
    exact nat.lt_add_of_pos_right (nat.succ_pos _) },
  exact lt_of_lt_of_le one
    (le_trans (nat.mul_le_mul h h) (nat.le_add_right _ _))
end

lemma pair_no_eq {x y u v : ℕ} (e : pair_no x y = pair_no u v) : x = u ∧ y = v :=
begin
  have s : x+y = u+v,
  { cases lt_trichotomy (x+y) (u+v) with h h,
    { exact false.elim ((ne_of_lt (pair_no_lt h)) e) },
    { cases h with h h, { exact h }, { exact false.elim ((ne_of_lt (pair_no_lt h)) e.symm) } } },
  unfold pair_no at e, rw s at e,
  have a : y = v := nat.add_left_cancel e, subst v, exact ⟨nat.add_right_cancel s,rfl⟩
end

lemma counted_nat : counted ℕ := ⟨id,λ a b h,h⟩

lemma counted.sigma (g : counted A) (h : ∀ a, counted (X a)) : counted (sigma X) :=
begin
  cases g with f hi, cases classical.axiom_of_choice h with k hk,
  refine ⟨λ x,pair_no (f x.fst) (k x.fst x.snd),_⟩,
  intros x y, cases x with a b, cases y with u v, intro e,
  have t := pair_no_eq e, have eq : a = u := hi t.1, subst u,
  have e' : b = v := hk a t.2, subst v
end

def read_index (l : list A) (i : fin l.length) := l.nth_le i.val i.2

lemma at_index {l : list A} {a : A} (h : a ∈ l) : ∃ i, read_index l i = a :=
begin
  induction l with b l ih,
  { cases h },
  { cases h with h h,
    { exact ⟨⟨0,nat.succ_pos _⟩,h.symm⟩ },
    { cases ih h with i e, exact ⟨⟨i.val.succ,nat.succ_lt_succ i.2⟩,e⟩ } }
end

lemma listed.numbered (h : listed A) : ∃ n : ℕ, ∃ f : fin n → A, surjective f :=
begin
  cases h with l h, exact ⟨l.length,read_index l,λ x,at_index (h x)⟩
end

lemma listed.counted (h : listed A) : counted A :=
begin
  cases h.numbered with n h, cases h with f h,
  cases classical.axiom_of_choice h with g hg,
  refine ⟨λ x,(g x).val,_⟩, intros x y e,
  have t : g x = g y := fin.eq_of_veq e,
  exact (hg x).symm.trans ((congr_arg f t).trans (hg y))
end

end ds

namespace ds
noncomputable theory
lemma listed_fin (n : ℕ) : listed (fin n) :=
begin
  induction n with n ih,
  { exact ⟨[],λ i,false.elim (nat.not_lt_zero i.val i.2)⟩ },
  let f : option (fin n) → fin (n+1) :=
    λ i,option.rec_on i ⟨0,nat.succ_pos _⟩ (λ j, ⟨j.val.succ,nat.succ_lt_succ j.2⟩),
  apply ih.opt.surj f, intro i, cases i with v hv, cases v with v,
  { exact ⟨none,rfl⟩ },
  { exact ⟨some ⟨v,nat.lt_of_succ_lt_succ hv⟩,rfl⟩ }
end

def family.countable (F : family) := counted F.X ∧ counted F.Y ∧ counted F.H

end ds
