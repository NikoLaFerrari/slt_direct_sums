/-
A disjoint union with a component index in every label. On two
or more inputs, every move stays in the same component.
-/
import .Imitates
noncomputable theory
namespace ds
open function
local attribute [instance] classical.prop_decidable
variables {D R J : Type} {A : J → family} {m n : ℕ}

lemma size.second (h : size D m) (b : 1 < m) (i : D) : ∃ j, j ≠ i :=
begin
  by_contra no,
  have uniq : ∀ j : D,j = i := λ j, classical.by_contradiction (λ p,no ⟨j,p⟩),
  have inj : injective (λ _ : D,()) := λ x y _,(uniq x).trans (uniq y).symm,
  exact (not_le_of_gt b) (h.le size_unit _ inj)
end

def joined (A : J → family) : family :=
{ X := Σ j : J,(A j).X,
  Y := Σ j : J,option (A j).Y,
  H := Σ j : J,(A j).H,
  val := λ r x,⟨r.fst, if h : x.fst = r.fst then
    some ((A r.fst).val r.snd (@eq.rec_on J x.fst (λ t,(A t).X) r.fst h x.snd)) else none⟩ }

lemma joined.countable (c : counted J) (fin : ∀ j,(A j).finite) :
    (joined A).countable :=
  ⟨c.sigma (λ j,(fin j).1.counted), c.sigma (λ j,(fin j).2.1.opt.counted),
    c.sigma (λ j,(fin j).2.2.counted)⟩

lemma joined.finite (c : listed J) (fin : ∀ j,(A j).finite) : (joined A).finite :=
  ⟨c.sigma (λ j,(fin j).1), c.sigma (λ j,(fin j).2.1.opt),
    c.sigma (λ j,(fin j).2.2)⟩

lemma joined_here (A : J → family) (j : J) (h : (A j).H) (x : (A j).X) :
  (joined A).val ⟨j,h⟩ ⟨j,x⟩ = ⟨j,some ((A j).val h x)⟩ :=
begin
  dsimp only [joined], rw dif_pos rfl
end

lemma joined_eq (A : J → family) (j : J) (u v : (A j).H) (x : (A j).X) :
  (A j).val u x = (A j).val v x ↔
    (joined A).val ⟨j,u⟩ ⟨j,x⟩ = (joined A).val ⟨j,v⟩ ⟨j,x⟩ :=
begin
  rw [joined_here,joined_here], split,
  { intro e, rw e },
  { intro e, exact option.some.inj (eq_of_heq (sigma.mk.inj e).2) }
end

lemma joined.component (A : J → family) (j : J) : simulates (joined A) (A j) :=
  λ D R q r _ _, ⟨λ i,⟨j,q i⟩,λ x,⟨j,r x⟩,λ x y i, joined_eq A j (r x) (r y) (q i)⟩

lemma joined_outside (A : J → family) (j : J) (h : (A j).H)
    (x : (joined A).X) (ne : x.fst ≠ j) :
    (joined A).val ⟨j,h⟩ x = ⟨j,none⟩ :=
begin
  dsimp only [joined], rw dif_neg ne
end

lemma sigma_pre {B : J → Type} {j : J} {x : sigma B} (h : x.fst = j) :
  ∃ u : B j,x = ⟨j,u⟩ :=
begin
  cases x with k y, change k = j at h, subst k, exact ⟨y,rfl⟩
end

end ds

namespace ds
noncomputable theory
variables {D R J : Type} {A : J → family} {m n : ℕ}

lemma joined.returns {q : D → (joined A).X} {r : R → (joined A).H}
    (d : size D m) (b : 1 < m) (c : cube ((joined A).trace q r))
    (x : R) (i : D) : ∃ y, (r y).fst = (r x).fst ∧
       move ((joined A).trace q r x) ((joined A).trace q r y) i :=
begin
  cases d.second b i with k ne,
  cases c.2.2 x i with y hy,
  have w := congr_arg (λ z : (joined A).Y,z.fst) (hy.2 k ne),
  exact ⟨y,w,hy⟩
end

lemma joined.back {q : D → (joined A).X} {r : R → (joined A).H}
    (d : size D m) (b : 1 < m) (c : cube ((joined A).trace q r)) :
    ∃ j,(A j).shatters m :=
begin
  cases c.2.1 with a,
  let j := (r a).fst,
  let S := {x : R // (r x).fst = j},
  have t : cube ((joined A).trace q (λ x : S,r x.val)),
  { refine ⟨c.1.sub _,⟨⟨a,rfl⟩⟩,_⟩,
    intros x i, cases joined.returns d b c x.val i with y hy,
    exact ⟨⟨y,hy.1.trans x.property⟩,hy.2⟩ },
  have rows : ∀ x : S,∃ v : (A j).H, r x.val = ⟨j,v⟩ :=
    λ x,sigma_pre x.property,
  cases classical.axiom_of_choice rows with v hv,
  have cols : ∀ i, ∃ u : (A j).X,q i = ⟨j,u⟩,
  { intro i, apply @sigma_pre J (λ u,(A u).X) j (q i), by_contra ne,
    cases t.2.1 with x, cases t.2.2 x i with y hy, apply hy.1,
    change (joined A).val (r y.val) (q i) = (joined A).val (r x.val) (q i),
    rw [hv,hv,joined_outside A j (v y) (q i) ne,joined_outside A j (v x) (q i) ne] },
  cases classical.axiom_of_choice cols with u hu,
  refine ⟨j,D,u,S,v,d,t.bijective_labels _⟩, intros x y i,
  change (joined A).val (r x.val) (q i) = (joined A).val (r y.val) (q i) ↔
         (A j).val (v x) (u i) = (A j).val (v y) (u i),
  rw [hv,hv,hu], exact (joined_eq _ _ _ _ _).symm
end

lemma joined.bound (d : ∀ j,(A j).at_most (n+1)) :
    (joined A).at_most (n+1) :=
begin
  intros m w, cases le_or_gt m 1 with h h,
  { exact le_trans h (nat.succ_pos _) },
  cases w with D w, cases w with q w, cases w with R w, cases w with r w,
  cases joined.back w.1 h w.2 with j hj, exact d j m hj
end

end ds
