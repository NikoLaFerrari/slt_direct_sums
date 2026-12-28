/-
Q3, sufficiency for arbitrary input, target and label types. All finite law tests are explicit.
-/
import .AgnosticCode
import .AgnosticNames

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

variables {x y : X} {a b c d : Y}

def regimes (T : H → X → Y) : Prop :=
  (∀ x, changes T x → identifying T x) ∨
    (∃ x y, changes T x ∧ changes T y ∧ different T x y ∧
      (∀ z, changes T z → same_part T x z ∨ same_part T y z) ∧
      (path T x y ∨
        (square T x y ∧ (∀ z, changes T z) ∧
          ∃ a c : Y, a ≠ c ∧ ∀ v, v = a ∨ v = c)))

lemma two_values {a c e f : Y} (pair : ∀ v : Y, v = a ∨ v = c) (ne : e ≠ f)
  (z : Y) : z = e ∨ z = f :=
begin
  by_contra v,
  rcases pair e with u|u; rcases pair f with t|t; rcases pair z with w|w;
    subst_vars; simp at *; assumption
end

lemma split_letters (hx : changes T x) (pair : ∀ v : Y, v = a ∨ v = c) :
  ∃ e f, letters T x e f ∧ (∃ i, T i x = e) ∧ (∃ i, T i x = f) :=
begin
  obtain ⟨i,k,ne⟩ := hx,
  exact ⟨_,_,⟨ne,λ h,two_values pair ne _⟩,⟨i,rfl⟩,⟨k,rfl⟩⟩
end

lemma binary_repr (hc : letters T x a c) {i j : H} (hi : T i x = a)
  (hj : T j x = c) (h : H) (z : X)
  (hp : same_part T x z ∨ ¬ changes T z) :
  T h z = if ((if T h x = c then tt else ff) : bool) = tt then T j z else T i z :=
begin
  cases hp,
  { rcases hc.2 h with e|e,
    { rw [if_neg (show T h x ≠ c,from λ w,hc.1 (e.symm.trans w)),if_neg (by simp : ff ≠ tt)],
      exact (hp h i).mp (e.trans hi.symm) },
    { rw [if_pos e, if_pos rfl], exact (hp h j).mp (e.trans hj.symm) } },
  { have hconst : ∀ k, T h z = T k z := λ k,by_contradiction (λ bad,hp ⟨h,k,bad⟩),
    split_ifs; exact hconst _ }
end
lemma two_axes (coverage : ∀ z, changes T z → same_part T x z ∨ same_part T y z)
  (f : letters T x a c) (g : letters T y b d)
  (lo : represented T x y a b) (hi₁ : represented T x y c b)
  (hi₂ : represented T x y a d)
  (extra : ¬represented T x y c d ∨ ((∀ z, changes T z) ∧
        ∃ e p : Y, e ≠ p ∧ ∀ v, v=e ∨ v=p)) :
  two_bit T :=
begin
  obtain ⟨i,ix,iy⟩ := lo,
  obtain ⟨j,jx,jy⟩ := hi₁,
  obtain ⟨k,kx,ky⟩ := hi₂,
  let axis := same_part T x,
  let alt : X → Y := λ z, if axis z then T j z else T k z,
  let t : H → bits := λ h,(if T h x=c then tt else ff, if T h y=d then tt else ff),
  refine ⟨axis,T i,alt,t,_,_⟩,
  { intro h, funext z, dsimp only [table,t,alt],
    by_cases h₁ : axis z,
    { rw [if_pos h₁,if_pos h₁], exact binary_repr f ix jx h z (or.inl h₁) },
    { rw [if_neg h₁,if_neg h₁], apply binary_repr g iy ky,
      by_cases hz : changes T z,
      { exact or.inl ((coverage z hz).resolve_left h₁) }, { exact or.inr hz } } },
  rcases extra with absent|⟨all_change,e,p,ep,hpair⟩,
  { left, intro h, dsimp only [t],
    by_cases h₁ : T h x=c,
    { have h₂ : T h y≠d := λ w,absent ⟨h,h₁,w⟩, simp [h₁,h₂] },
    { simp [h₁] } },
  { right, intro z,
    have hi : T i z ≠ alt z,
    { dsimp only [alt], by_cases h₁ : axis z,
      { rw [if_pos h₁], exact λ w,f.1 (ix.symm.trans (((h₁ i j).mpr w).trans jx)) },
      { rw [if_neg h₁],
        have h₂ := (coverage z (all_change z)).resolve_left h₁,
        exact λ w,g.1 (iy.symm.trans (((h₂ i k).mpr w).trans ky)) } },
    exact ⟨hi,λ v, (two_values hpair hi v).imp eq.symm eq.symm⟩ }
end

lemma two_from_regimes (hx : changes T x) (hy : changes T y)
  (cov : ∀ z, changes T z → same_part T x z ∨ same_part T y z)
  (case2 : path T x y ∨
    (square T x y ∧ (∀ z, changes T z) ∧
      ∃ a c : Y, a ≠ c ∧ ∀ v, v = a ∨ v = c)) :
  two_bit T :=
begin
  rcases case2 with ⟨a,c,b,d,f,g,u,v,w,absent⟩|⟨sq,allz,e,p,hne,hpair⟩,
  { exact two_axes cov f g u w v (or.inl absent) },
  obtain ⟨a,c,f,⟨i,hi⟩,⟨i',hi'⟩⟩ := split_letters hx hpair,
  obtain ⟨b,d,g,⟨j,hj⟩,⟨j',hj'⟩⟩ := split_letters hy hpair,
  refine two_axes cov f g _ _ _ (or.inr ⟨allz,e,p,hne,hpair⟩),
  { rw [← hi,← hj], exact sq i j },
  { rw [← hi',← hj], exact sq i' j },
  { rw [← hi,← hj'], exact sq i j' }
end

/-- The strict 2/7 test on all empirical lists, the geometric criterion
and existence of a single learner with excess at most 1/4 on every
finite law with arbitrary real weights are equivalent. -/
theorem one_sample_classification (T : H → X → Y) [nonempty H] :
  ((∃ L, below T L) ↔ regimes T) ∧ (regimes T ↔ ∃ L, quarter T L) :=
begin
  have ha : (∃ L, below T L) → regimes T,
  { rintro ⟨L,hL⟩, exact one_sample_necessity hL },
  have hb : regimes T → ∃ L, quarter T L,
  { rintro (basic|⟨x,y,hx,hy,_,cov,case2⟩),
    { exact ⟨_,single_partition basic⟩ },
    { exact use_cycle (two_from_regimes hx hy cov case2) } },
  have hc : (∃ L, quarter T L) → ∃ L, below T L,
  { rintro ⟨L,hL⟩, exact ⟨L,quarter_below hL⟩ },
  exact ⟨⟨ha,hc ∘ hb⟩,⟨hb,ha ∘ hc⟩⟩
end
end agnostic
end ds_audit
