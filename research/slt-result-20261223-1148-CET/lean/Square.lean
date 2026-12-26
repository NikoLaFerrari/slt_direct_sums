/-
Marginal and joint witnesses. The product witness uses *all* pairs
of sample rows with opposite bit vectors. Its positions are aligned
except for the last two inputs (color and constant), which are exchanged.
-/
import .Moves
noncomputable theory
namespace ds
open input
variables {I : Type}

def pick : option I → input I
| none := hue
| (some i) := slot i ff

lemma pick_inj : function.injective (@pick I) :=
begin
  intros i j h, cases i with i; cases j with j,
  { refl }, { cases h }, { cases h }, { cases h, refl }
end

namespace system
variables (H : system I)

theorem marginal {k : ℕ} (sizeI : size I k) (p : H.P) (c : H.all_colors) :
  H.model.dim (k+1) :=
begin
  refine ⟨_,marginal_bound sizeI p⟩,
  let good := λ s : H.sample, s.b = (λ _,ff),
  let R := {s : H.sample // good s},
  cases H.realize (λ _,ff) with s hs,
  refine ⟨option I,pick,R,subtype.val,sizeI.opt,H.samples.sub good,⟨⟨s,hs⟩⟩,_⟩,
  intros x i,
  have mobile : H.mobile x.val (pick i),
  { cases i with i,
    { exact H.move_hue c x.val },
    { exact H.move_slot x.val i ff (congr_fun x.property i).symm } },
  cases mobile with t ht,
  exact ⟨⟨t,ht.1.trans x.property⟩,ht.2.1,λ j ne,ht.2.2 _ (λ eq,ne (pick_inj eq))⟩
end

def opposite (p : H.sample × H.sample) := ∀ i, p.1.b i ≠ p.2.b i
def duo := {p : H.sample × H.sample // H.opposite p}
def joint (p : H.duo) (i : input I) := (H.read p.val.1 i,H.read p.val.2 (dual i))

lemma duo_listed : listed H.duo := (H.samples.prod H.samples).sub _
lemma duo_nonempty : nonempty H.duo :=
begin
  cases H.realize (λ _,ff) with s hs, cases H.realize (λ _,tt) with t ht,
  exact ⟨⟨(s,t),show ∀ i, s.b i ≠ t.b i, by rw [hs,ht]; exact λ _, bool.ff_ne_tt⟩⟩
end

lemma left_mobile (p : H.duo) {a : input I} (h : H.mobile p.val.1 a) :
  ∃ q, move (H.joint p) (H.joint q) a :=
begin
  cases h with s hs,
  have opp : H.opposite (s,p.val.2) := λ i eq,
    p.property i ((congr_fun hs.1 i).symm.trans eq),
  refine ⟨⟨(s,p.val.2),opp⟩,_,_⟩,
  { intro eq, exact hs.2.1 (congr_arg prod.fst eq) },
  { intros j ne, exact paired_eq (hs.2.2 j ne) rfl }
end

lemma right_mobile (p : H.duo) {a : input I} (h : H.mobile p.val.2 (dual a)) :
  ∃ q, move (H.joint p) (H.joint q) a :=
begin
  cases h with t ht,
  have opp : H.opposite (p.val.1,t) := λ i eq,
    p.property i (eq.trans (congr_fun ht.1 i)),
  refine ⟨⟨(p.val.1,t),opp⟩,_,_⟩,
  { intro eq, exact ht.2.1 (congr_arg prod.snd eq) },
  { intros j ne, exact paired_eq rfl (ht.2.2 _ (λ eq,ne (dual_inj eq))) }
end

lemma both_flip (p : H.duo) (i : I) (l : p.val.1.x i = (H.g i).root)
  (r : p.val.2.x i = (H.g i).root) : ∃ q, move (H.joint p) (H.joint q) (tag i) :=
begin
  cases H.flip_tag p.val.1 i l with s hs, cases H.flip_tag p.val.2 i r with t ht,
  have opp : H.opposite (s,t),
  { change ∀ j, s.b j ≠ t.b j, rw [hs.1,ht.1], intro j,
    by_cases e : j = i,
    { subst j, rw [put_self,put_self], intro eq, have u := congr_arg bnot eq,
      rw [bool_twice,bool_twice] at u, exact p.property i u },
    { rw [put_ne _ _ e,put_ne _ _ e], exact p.property j } },
  refine ⟨⟨(s,t),opp⟩,_,_⟩,
  { intro eq, exact hs.2.1 (congr_arg prod.fst eq) },
  { intros j ne, have e : dual j ≠ dual (tag i) := λ eq,ne (dual_inj eq),
    exact paired_eq (hs.2.2 j ne) (ht.2.2 _ e) }
end

lemma joint_cube (p : H.R) (c : H.all_colors) : cube H.joint :=
begin
  refine ⟨H.duo_listed,H.duo_nonempty,_⟩, intros s a,
  cases a with i i d,
  { by_cases l : s.val.1.x i = (H.g i).root,
    { by_cases r : s.val.2.x i = (H.g i).root,
      { exact H.both_flip s i l r },
      { exact H.right_mobile s (H.move_tag p _ i r) } },
    { exact H.left_mobile s (H.move_tag p _ i l) } },
  { by_cases act : d = s.val.1.b i,
    { exact H.left_mobile s (H.move_slot _ i d act) },
    { have ok : d = s.val.2.b i :=
        (bool_eq_of_ne act).symm.trans (bool_eq_of_ne (ne.symm (s.property i))),
      exact H.right_mobile s (H.move_slot _ i d ok) } },
  { exact H.left_mobile s (H.move_hue c _) },
  { exact H.right_mobile s (H.move_hue c _) }
end

theorem square_lower {k : ℕ} (sizeI : size I k) (p : H.R) (c : H.all_colors) :
  (H.model.product H.model).shatters (k*3+2) :=
  ⟨input I,λ i,(i,dual i),H.duo,subtype.val,input.count sizeI,H.joint_cube p c⟩

end system
end ds
namespace ds

def anchor (F : family) := ∃ i, ∀ h k, F.val h i = F.val k i

/-- The lower construction, independent of any previous product theorem. -/
theorem square_witness (k : ℕ) :
  ∃ F : family, F.finite ∧ F.inhabited ∧ anchor F ∧ size F.X (k*3+2) ∧
    F.dim (k+1) ∧ (F.product F).shatters (k*3+2) :=
begin
  cases systems k with I h, cases h with H h, cases h with hi h,
  exact ⟨H.model,H.model_finite,H.model_inhabited,⟨input.blank,λ x y,rfl⟩,
         input.count hi,H.marginal hi h.2.1 h.2.2,H.square_lower hi h.1 h.2.2⟩
end

theorem eight_witness :
  ∃ F : family, F.finite ∧ F.inhabited ∧ size F.X 8 ∧
    F.dim 3 ∧ (F.product F).shatters 8 :=
begin
  cases square_witness 2 with F h,
  exact ⟨F,h.1,h.2.1,h.2.2.2⟩
end

end ds
