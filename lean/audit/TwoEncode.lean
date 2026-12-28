/-
Sufficiency on arbitrary spaces. Constants are always predicted correctly and observations outside the two valid symbols can be ignored at test time.
-/
import .TwoDraw

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace duo
open tab

variables {sq : bool} {W : policy} {v : ℝ}

def reduced : tab → tab
| fixed := miss
| i := i

lemma mixed (s : list Z) (q : Z → ℝ) (r : Z → tab) (f : tab → ℝ) :
  wt s q (λ i, f (reduced (r i))) =
  mix (freq s q r a) (freq s q r b) (freq s q r c) (freq s q r d)
    (freq s q r fixed+freq s q r miss) f :=
begin
  rw [by_tag s q r (λ j, f (reduced j))], simp [reduced,mix], ring
end

lemma add_test_constant (A B C D E u : ℝ) (f : tab → ℝ) :
   mix A B C D E (λ i,u + f i) =
   (A+B+C+D+E)*u + mix A B C D E f :=
by unfold mix; ring

lemma diff_eq (s : list Z) (q : Z → ℝ) (r : Z → tab) (t : bits) (W : policy) :
  (mass s q)^2 * wt s q (λ k, points t (r k)) -
    wt s q (λ i, wt s q (λ j, wt s q (λ k,
       points (W (reduced (r i)) (reduced (r j))) (r k)))) =
    regret W t (freq s q r a) (freq s q r b) (freq s q r c) (freq s q r d)
        (freq s q r fixed+freq s q r miss) :=
begin
  rw [mixed s q r (λ m, wt s q (λ j, wt s q
      (λ k,points (W m (reduced (r j))) (r k))))],
  have inner : ∀ m, wt s q (λ j, wt s q
        (λ k,points (W m (reduced (r j))) (r k))) =
    mix (freq s q r a) (freq s q r b) (freq s q r c) (freq s q r d)
      (freq s q r fixed+freq s q r miss)
      (λ n, wt s q (λ k,points (W m n) (r k))) :=
    λ m,mixed s q r (λ n, wt s q (λ k,points (W m n) (r k))),
  simp_rw [inner,direct_success,agree,add_test_constant],
  rw [mass_by_tag s q r,regret], ring
end

def encoded (T : H → X → Y) (sq : bool) : Prop :=
  ∃ (axis : X → Prop) (lo hi : X → Y) (t : H → bits),
    (∀ i,T i = table axis lo hi (t i)) ∧ (∀ i, allowed sq (t i)) ∧
    (sq=tt → ∀ x,lo x ≠ hi x ∧ ∀ y, lo x=y ∨ hi x=y)

lemma encode_upper (repr : encoded T sq) (success : works sq W v) :
   ∃ F, guarantee2 T F v :=
begin
  obtain ⟨axis,lo,hi,t,repr,sub,full⟩ := repr,
  let r := tag axis lo hi,
  let F : learner X Y := λ z w,
     table axis lo hi (W (reduced (r z)) (reduced (r w))),
  use F, intros I z s q hq h,
  let m := λ i,r (z i),
  have tf : ∀ k, reward (T h) (z k) = points (t h) (m k),
  { intro k, rw [repr h], exact tag_correct _ _ _ _ _ },
  have rule : ∀ i j k, reward (F (z i) (z j)) (z k) =
    points (W (reduced (m i)) (reduced (m j))) (m k) := λ i j k,tag_correct _ _ _ _ _,
  simp_rw [tf,rule],
  rw [diff_eq, mass_by_tag s q m],
  rw [show freq s q m fixed + freq s q m miss + freq s q m a + freq s q m b +
       freq s q m c + freq s q m d = freq s q m a+freq s q m b+freq s q m c+
        freq s q m d+(freq s q m fixed+freq s q m miss),by ring],
  have pos : ∀ j, 0 ≤ freq s q m j := freq_nonneg hq,
  apply success _ (sub h) _ _ _ _ _ (pos _) (pos _) (pos _) (pos _) (add_nonneg (pos _) (pos _)),
  intro ht,
  have no : ∀ i,m i ≠ fixed ∧ m i ≠ miss,
  { intro i,
    obtain ⟨e,he⟩ := full ht (z i).1, rcases he (z i).2 with l|l,
    { have hh : (z i).2 ≠ hi (z i).1 := λ f, e (l.trans f),
      by_cases v : axis (z i).1; simp [m,r,tag,e,l,v,hh] },
    { have h' : lo (z i).1 ≠ (z i).2 := λ f,e (f.trans l.symm),
      by_cases v : axis (z i).1; simp [m,r,tag,e,l,h',v] } },
  unfold freq,
  have non1 : ∀ i,m i ≠ fixed := λ i,(no i).1,
  have non2 : ∀ i,m i ≠ miss := λ i,(no i).2,
  simp_rw [if_neg (non1 _),if_neg (non2 _),wt_const], simp
end

end duo

end agnostic
end ds_audit
