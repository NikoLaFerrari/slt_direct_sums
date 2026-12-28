/-
Isolate words with zero or one valid observation, including their likelihoods.
-/
import .VoteRefresh

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace mode

open sparse
variables {I Z : Type}

def empty_word (I Z : Type) : I → option Z := λ _,none

def solo (i : I) (a : Z) := change_at i (some a) (empty_word I Z)

lemma solo_some (i : I) (a : Z) : solo i a i = some a := here _ _ _

lemma solo_blank {i j : I} (h : j ≠ i) (a : Z) : solo i a j = none :=
  away h _ _

lemma solo_ne (i : I) (a : Z) : solo i a ≠ empty_word I Z :=
begin
  intro h, have e := solo_some i a, rw [h] at e, cases e
end

lemma solo_equal {i j : I} {a b : Z} :
    solo i a = solo j b ↔ i=j ∧ a=b :=
begin
  refine ⟨λ h,_,_⟩,
  { have k := solo_some i a,
    rw [h] at k,
    by_cases g : i=j,
    { subst j, rw [solo_some] at k, exact ⟨rfl,(option.some.inj k).symm⟩ },
    { rw [solo_blank g] at k, contradiction } },
  { rintro ⟨rfl,rfl⟩, refl }
end

def alone (x : I → option Z) := ∃ i a,x=solo i a

variables [fintype I] [fintype Z]

lemma turn_solo (i : I) (a : Z) (π : equiv.perm Z) :
    turn π (solo i a) = solo i (π a) :=
begin
  funext j, unfold turn, by_cases e : j=i,
  { subst j, rw [solo_some,solo_some], refl },
  { rw [solo_blank e,solo_blank e], refl }
end

lemma alone_turn (x : I → option Z) (π : equiv.perm Z) :
    alone (turn π x) ↔ alone x :=
begin
  split,
  { rintro ⟨i,a,h⟩,
    have E : turn π.symm (turn π x) = x,
    { funext j, unfold turn, cases x j; simp },
    refine ⟨i,π.symm a,_⟩, rw [h,turn_solo] at E, exact E.symm },
  { rintro ⟨i,a,rfl⟩, exact ⟨i,π a,turn_solo i a π⟩ }
end

lemma fill_solo [nonempty Z] (i : I) (a : Z) (y : I → Z) :
   filled (solo i a) y = change_at i a y :=
begin
  funext j, unfold filled, by_cases e : j=i,
  { subst j, rw [solo_some,here], refl },
  { rw [solo_blank e,away e], refl }
end

lemma empty_chance (t : ℝ) (w : Z → ℝ) (I : Type) [fintype I] :
  samples (marked t w) (empty_word I Z) = t^fintype.card I :=
  (prod_const t).trans (by rw [card_univ])

lemma solo_chance (t : ℝ) (w : Z → ℝ) (i : I) (a : Z) :
    samples (marked t w) (solo i a) = t^(fintype.card I-1)*w a :=
begin
  unfold samples, rw [←prod_erase_mul _ _ (mem_univ i),solo_some,with_name],
  have E : (∏ j in univ.erase i, marked t w (solo i a j)) = ∏ j in univ.erase i,t :=
    prod_congr rfl (λ j hj,by rw [solo_blank (mem_erase.mp hj).1,with_none]),
  rw [E,prod_const,card_erase_of_mem (mem_univ i),card_univ]
end

variables [nonempty I]

lemma blank_iff (x : I → option Z) :
   drop x=none ↔ x=empty_word I Z :=
  (no_votes x).trans ⟨λ h,funext h,λ h i,congr_fun h i⟩

lemma drop_solo (i : I) (a : Z) : drop (solo i a) = some a :=
begin
  by_cases e : select (score (solo i a))=i,
  { unfold drop, rw [e,solo_some] },
  { exact false.elim (solo_ne i a ((blank_iff _).mp (solo_blank e a))) }
end

end mode

end agnostic
end ds_audit
