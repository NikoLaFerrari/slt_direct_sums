/-
The path and square hypotheses use the same definitions as the one-observation classification.
-/
import .TwoRestrict
import .TwoEncode

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace duo
open tab

variables {x y : X} {p q r s : Y} {sq : bool}

lemma encode_both
  (cov : ∀ z, changes T z → same_part T x z ∨ same_part T y z)
  (f : letters T x p q) (g : letters T y r s)
  (lo : represented T x y p r) (hi₁ : represented T x y q r)
  (hi₂ : represented T x y p s)
  (last : represented T x y q s ↔ sq = tt)
  (full : sq=tt → (∀ z, changes T z) ∧ ∃ e p : Y, e ≠ p ∧ ∀ v, v=e ∨ v=p) :
  shadow T sq ∧ encoded T sq :=
begin
  split,
  { refine ⟨x,y,p,q,r,s,f.1,g.1,_⟩,
    rintro ⟨i,j⟩ ok, cases i; cases j; simp,
    { exact lo }, { exact hi₂ }, { exact hi₁ },
    { exact last.mpr (ok.resolve_left (λ h,h rfl)) } },
  obtain ⟨i,ix,iy⟩ := lo,
  obtain ⟨j,jx,jy⟩ := hi₁,
  obtain ⟨k,kx,ky⟩ := hi₂,
  let axis := same_part T x,
  let alt : X → Y := λ z, if axis z then T j z else T k z,
  let t : H → bits := λ h,(if T h x=q then tt else ff, if T h y=s then tt else ff),
  refine ⟨axis,T i,alt,t,_,_,_⟩,
  { intro h, funext z, dsimp only [table,t,alt],
    by_cases h₁ : axis z,
    { rw [if_pos h₁,if_pos h₁], exact binary_repr f ix jx h z (or.inl h₁) },
    { rw [if_neg h₁,if_neg h₁], apply binary_repr g iy ky,
      by_cases hz : changes T z,
      { exact or.inl ((cov z hz).resolve_left h₁) }, { exact or.inr hz } } },
  { intro h, by_cases h₁ : T h x=q,
    { by_cases h₂ : T h y=s,
      { exact or.inr (last.mp ⟨h,h₁,h₂⟩) },
      { left, simp [t,h₂] } },
    { left, simp [t,h₁] } },
  { intros h z, obtain ⟨all,e,w,ew,pair⟩ := full h,
    have hi : T i z ≠ alt z,
    { dsimp only [alt], by_cases h₁ : axis z,
      { rw [if_pos h₁], exact λ w,f.1 (ix.symm.trans (((h₁ i j).mpr w).trans jx)) },
      { rw [if_neg h₁],
        have h₂ := (cov z (all z)).resolve_left h₁,
        exact λ w,g.1 (iy.symm.trans (((h₂ i k).mpr w).trans ky)) } },
    exact ⟨hi,λ v, (two_values pair hi v).imp eq.symm eq.symm⟩ }
end

lemma encode_path (cov : ∀ z, changes T z → same_part T x z ∨ same_part T y z)
  (p : path T x y) : shadow T ff ∧ encoded T ff :=
begin
  obtain ⟨p,q,r,s,l,e,a,b,c,d⟩ := p,
  exact encode_both cov l e a c b (by simp [d]) (by simp)
end

lemma encode_square (cov : ∀ z, changes T z → same_part T x z ∨ same_part T y z)
  (sq : square T x y) (all : ∀ z, changes T z)
  (two : ∃ e p : Y, e ≠ p ∧ ∀ v, v=e ∨ v=p) : shadow T tt ∧ encoded T tt :=
begin
  obtain ⟨e,w,ew,pair⟩ := two,
  obtain ⟨p,q,f,⟨i,hi⟩,⟨i',hi'⟩⟩ := split_letters (all x) pair,
  obtain ⟨r,s,g,⟨j,hj⟩,⟨j',hj'⟩⟩ := split_letters (all y) pair,
  refine encode_both cov f g _ _ _ _ (λ _,⟨all,e,w,ew,pair⟩),
  { rw [← hi,← hj], exact sq i j },
  { rw [← hi',← hj], exact sq i' j },
  { rw [← hi,← hj'], exact sq i j' },
  { rw [← hi',← hj'], exact ⟨λ _,rfl,λ _,sq i' j'⟩ }
end

end duo

end agnostic
end ds_audit
