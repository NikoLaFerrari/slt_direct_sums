/-
Three names per axis already force 1/2 for the one-observation square
with a constant input and an identifying input.
-/
import .AgnosticSquare

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

def at_least_three (T : H → X → Y) : Prop :=
  ∃ i j k, T i ≠ T j ∧ T j ≠ T k ∧ T k ≠ T i

def tracks (T : H → X → Y) : Prop :=
  (∀ x, changes T x → identifying T x) ∧ (∃ x, ¬ changes T x) ∧ (∃ z, changes T z)

lemma equal_at {x : X} (hx : ¬ changes T x) (h k : H) :
  T h x = T k x := by_contradiction (λ bad,hx ⟨h,k,bad⟩)

lemma not_all (h : tracks T) : ¬ ∀ x, identifying T x :=
begin
  obtain ⟨_,⟨x,hx⟩,⟨z,i,j,ne⟩⟩ := h,
  exact λ id, ne (congr_fun (id x i j (equal_at hx i j)) z)
end

lemma miss_pair {a b c : Z} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (u v : Z) :
   (u ≠ a ∧ v ≠ a) ∨ (u ≠ b ∧ v ≠ b) ∨ (u ≠ c ∧ v ≠ c) :=
begin
  by_contra h,
  have all : ∀ t, t=a ∨ t=b ∨ t=c → u=t ∨ v=t,
  { rintro _ (rfl|rfl|rfl); by_contra m;
    have bad := not_or_distrib.mp m,
    { exact h (or.inl bad) }, { exact h (or.inr (or.inl bad)) },
    { exact h (or.inr (or.inr bad)) } },
  rcases all a (or.inl rfl) with e|e;
    rcases all b (or.inr (or.inl rfl)) with f|f;
      rcases all c (or.inr (or.inr rfl)) with g|g;
        subst_vars; simp at *; contradiction
end

lemma grid_obstruction {Z : Type} (F G : Y → Z) (A B : H → Y)
    (u v : H) (uv : A u ≠ A v) (i j k : H) (ij : B i ≠ B j) (jk : B j ≠ B k)
    (ki : B k ≠ B i) (f : H → Z) (g : H → Z)
    (fi : function.injective F) (gi : function.injective G)
    (all : ∀ s t, f s = F (B t) ∨ g t = G (A s)) : false :=
begin
  have covers : ∀ t, f u = F (B t) ∨ f v = F (B t),
  { intro t, rcases all u t with e|e,
    { exact or.inl e }, rcases all v t with h|h,
    { exact or.inr h }, { exact false.elim (uv (gi (e.symm.trans h))) } },
  rcases miss_pair (fi.ne ij) (fi.ne jk) (fi.ne ki) (f u) (f v) with e|e|e,
  { exact (covers i).elim e.1 e.2 },
  { exact (covers j).elim e.1 e.2 },
  { exact (covers k).elim e.1 e.2 }
end

theorem three_lower (ht : tracks T) (three : at_least_three T)
    (L) (v : ℝ) (g : guarantee (tensor T) L v) : 1/2 ≤ v :=
begin
  obtain ⟨allid,⟨x,hx⟩,⟨z,hz⟩⟩ := ht,
  obtain ⟨i,j,k,a,b,c⟩ := three,
  let A : H → Y := λ s,T s z,
  let F : Y → Y × Y := λ y,(T i x,y),
  let G : Y → Y × Y := λ y,(y,T i x),
  let f := λ s,L ((z,x),G (A s)) (x,z),
  let g' := λ t,L ((x,z),F (A t)) (z,x),
  have ha : A i ≠ A j := λ e,a (allid z hz _ _ e),
  have hb : A j ≠ A k := λ e,b (allid z hz _ _ e),
  have hc : A k ≠ A i := λ e,c (allid z hz _ _ e),
  by_contra bad,
  refine grid_obstruction F G A A i j ha i j k ha hb hc f g'
      (λ _ _ h,congr_arg prod.snd h) (λ _ _ h,congr_arg prod.fst h) _,
  intros s t,
  have e := cross g (lt_of_not_ge bad) (s,t) (z,x) (x,z),
  dsimp only [obs,tensor] at e,
  rw [equal_at hx s i,equal_at hx t i] at e, exact e
end

end agnostic
end ds_audit
