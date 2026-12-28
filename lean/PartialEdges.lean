/-
Zero and infinite marginal dimensions for partial families. The dimension
uses fully defined traces, even at repeated product coordinates.
-/
import .AllProducts
noncomputable theory
namespace ds
namespace partial_family
local attribute [instance] classical.prop_decidable

variables {J : Type} {A : J → partial_family} {F : partial_family} {n : ℕ}

def live (F : partial_family) := ∃ (h : F.H) (x : F.X), F.ok h x
def unbounded (F : partial_family) := ¬ ∃ k : ℕ, F.at_most k
def keep_only (A : J → partial_family) (P : J → Prop) : {j // P j} → partial_family :=
  λ j,A j.val

lemma has_entry (w : F.shatters (n+1)) : F.live :=
begin
  cases w with D w, cases w with q w, cases w with R w, cases w with r w,
  cases w.1.choose with i, cases w.2.1.2.1 with x,
  exact ⟨r x,q i,w.2.2 x i⟩
end

lemma at_zero :
    F.at_most 0 ↔ ∀ (x : F.X) (a b : F.H),
      F.ok a x → F.ok b x → F.val a x = F.val b x :=
begin
  split,
  { intros h x a b u v, by_contra ne,
    let g : bool → F.H := λ j,cond j a b,
    have c : F.shatters 1,
    { refine ⟨unit,λ _,x,bool,g,size_unit,⟨listed_bool,⟨tt⟩,_⟩,_⟩,
      { intros k i, cases i, cases k,
        { exact ⟨tt,ne,λ j hn,by cases j; exact (hn rfl).elim⟩ },
        { exact ⟨ff,λ e,ne e.symm,λ j hn,by cases j; exact (hn rfl).elim⟩ } },
      { intros k i,cases k,exact v,exact u } },
    exact nat.not_succ_le_zero _ (h 1 c) },
  { intros h m w, cases m with n,
    { exact le_refl _ },
    cases w with D w, cases w with q w, cases w with R w, cases w with r w,
    cases w.1.choose with i, cases w.2.1.2.1 with x,
    cases w.2.1.2.2 x i with y e,
    exact (e.1 (h (q i) (r y) (r x) (w.2.2 y i) (w.2.2 x i))).elim }
end

lemma factor_live (w : (product_of A).shatters (n+1)) (j : J) : (A j).live :=
begin
  cases has_entry w with h g,cases g with x u,
  exact ⟨h j,x j,u j⟩
end

lemma drop_zero {P : J → Prop} (d : ∀ j,¬P j → (A j).at_most 0)
    (w : (product_of A).shatters n) : (product_of (keep_only A P)).shatters n :=
begin
  cases w with D w, cases w with q w, cases w with R w, cases w with r w,
  refine ⟨D,λ i j,q i j.val,R,λ x j,r x j.val,w.1,w.2.1.bijective_labels _,
         λ x i j,w.2.2 x i j.val⟩,
  intros x y i, split,
  { intro e,funext j,have uu := congr_fun e j.val,exact uu },
  { intro e,funext j,by_cases b : P j,
    { have uu := congr_fun e (⟨j,b⟩ : {j // P j}),exact uu },
    { exact at_zero.1 (d j b) _ _ _ (w.2.2 x i j) (w.2.2 y i j) } }
end


lemma attach {P : J → Prop} (d : ∀ j,¬P j → (A j).live)
    (w : (product_of (keep_only A P)).shatters n) : (product_of A).shatters n :=
begin
  cases w with D w, cases w with q w, cases w with R w, cases w with r w,
  let h := λ j (b : ¬P j),classical.some (d j b),
  let v := λ j (b : ¬P j),classical.some (classical.some_spec (d j b)),
  let q' : D → (product_of A).X := λ i j,if b : P j then q i ⟨j,b⟩ else v j b,
  let r' : R → (product_of A).H := λ x j,if b : P j then r x ⟨j,b⟩ else h j b,
  refine ⟨D,q',R,r',w.1,w.2.1.bijective_labels _,_⟩,
  { intros x y i, split,
    { intro e,funext j,
      change (A j).val (r' x j) (q' i j)=(A j).val (r' y j) (q' i j),
      dsimp only [r',q'],by_cases b : P j,
      { rw [dif_pos b,dif_pos b,dif_pos b], have uu := congr_fun e (⟨j,b⟩ : {j // P j}),exact uu },
      { rw [dif_neg b,dif_neg b,dif_neg b] } },
    { intro e,funext j,cases j with j b,have u := congr_fun e j,
      change (A j).val (r' x j) (q' i j)=(A j).val (r' y j) (q' i j) at u,
      dsimp only [r',q'] at u,rw [dif_pos b,dif_pos b,dif_pos b] at u, exact u } },
  { intros x i j,change (A j).ok (r' x j) (q' i j),dsimp only [r',q'],by_cases b : P j,
    { rw [dif_pos b,dif_pos b],exact w.2.2 x i (⟨j,b⟩ : {j // P j}) },
    { rw [dif_neg b,dif_neg b],exact classical.some_spec (classical.some_spec (d j b)) } }
end


lemma carry {s : J} (h : ∀ j,(A j).live) (w : (A s).shatters (n+1)) :
  (product_of A).shatters (n+1) :=
begin
  have g : ∀ j,∃ p : portion (A j), p.class_of.inhabited ∧
                   (j=s → p.class_of.shatters (n+1)),
  { intro j,by_cases b : j=s,
    { subst j,cases find_portion w with p e,
      exact ⟨p,positive_family e,λ _,e⟩ },
    { cases h j with r b', cases b' with x v,
      exact ⟨⟨unit,unit,λ _,x,λ _,r,λ _ _,v⟩,⟨⟨()⟩,⟨()⟩⟩,λ e,(b e).elim⟩ } },
  cases classical.axiom_of_choice g with p k,
  have g' : ∀ j,(p j).class_of.inhabited := λ j,(k j).1,
  exact product_witness.2 ⟨p,one_in_tensor g' ((k s).2 rfl)⟩
end

lemma unbounded_product {s : J} {l : list J} (h : covers s l) :
  (product_of A).unbounded ↔ (∀ j,(A j).live) ∧ ∃ j,(A j).unbounded :=
begin
  split,
  { intro u,split,
    { intro j,by_contra v,
      apply u,refine ⟨0,_⟩,intros k w,cases k with k,
      { exact le_refl _ },{ exact (v (factor_live w j)).elim } },
    { by_contra v,
      have f : ∀ j,∃ k : ℕ,(A j).at_most k,
      { intro j,by_contra neg,exact v ⟨j,neg⟩ },
      cases classical.axiom_of_choice f with k g,
      exact u ⟨many_max k s l,upper h (λ j m a,le_trans (g j m a) (nat.le_succ _))⟩ } },
  { intro a,cases a.2 with j u,intro b,cases b with m g,
    apply u,refine ⟨m,_⟩,intros k w,cases k with k,
    { exact nat.zero_le m },
    { exact g _ (carry a.1 w) } }
end


lemma at_zero_product :
    (product_of A).at_most 0 ↔ (∃ j,¬(A j).live) ∨ ∀ j,(A j).at_most 0 :=
begin
  split,
  { intro g,by_cases v : ∃ j,¬(A j).live,
    { exact or.inl v },
    have l : ∀ j,(A j).live,
    { intro j,by_contra a,exact v ⟨j,a⟩ },
    right,intros j k w,cases k with k,
    { exact le_refl _ },{ exact g _ (carry l w) } },
  { intro g,cases g with g g,
    { cases g with j v,intros k w,cases k with k,
      { exact le_refl _ },{ exact (v (factor_live w j)).elim } },
    { apply at_zero.2,intros x u v a b,funext j,
      exact at_zero.1 (g j) _ _ _ (a j) (b j) } }
end

lemma empty_trace : F.shatters 0 ↔ nonempty F.H :=
begin
  split,
  { intro w,cases w with D w,cases w with q w,cases w with R w,cases w with r w,
    cases w.2.1.2.1 with x,exact ⟨r x⟩ },
  { intro h,cases h with x,exact ⟨empty,λ i,empty.rec _ i,unit,λ _,x,size_empty,
      ⟨listed_unit,⟨()⟩,λ _ i,empty.rec _ i⟩,λ _ i,empty.rec _ i⟩ }
end

lemma zero_product :
    (product_of A).dim 0 ↔ (∀ j,nonempty (A j).H) ∧
        ((∃ j,¬(A j).live) ∨ ∀ j,(A j).at_most 0) :=
begin
  split,
  { intro c,cases empty_trace.1 c.1 with r, exact ⟨λ j,⟨r j⟩,at_zero_product.1 c.2⟩ },
  { intro c,exact ⟨empty_trace.2 ⟨λ j,classical.choice (c.1 j)⟩,at_zero_product.2 c.2⟩ }
end

/-- All boundary cases. A factor can be omitted exactly as indicated
    for positive witnesses. A missing entry blocks even unbounded partners. -/
theorem edges :
  (∀ F : partial_family,F.at_most 0 ↔ ∀ (x : F.X) (a b : F.H),
     F.ok a x → F.ok b x → F.val a x = F.val b x) ∧
  (∀ (J : Type) (A : J → partial_family),
    ((product_of A).dim 0 ↔ (∀ j,nonempty (A j).H) ∧
      ((∃ j,¬(A j).live) ∨ ∀ j,(A j).at_most 0)) ∧
    (∀ (P : J → Prop), (∀ j,¬P j → (A j).at_most 0) → ∀ n : ℕ,
      (product_of A).shatters (n+1) ↔
      (product_of (keep_only A P)).shatters (n+1) ∧ (∀ j,¬P j → (A j).live)) ∧
    (∀ (s : J) (l : list J),covers s l →
      ((product_of A).unbounded ↔ (∀ j,(A j).live) ∧ ∃ j,(A j).unbounded))) :=
  ⟨λ _,at_zero,λ J A,⟨zero_product,
    λ P d n,⟨λ w,⟨drop_zero d w,λ j _,factor_live w j⟩,λ w,attach w.2 w.1⟩,
    λ s l h,unbounded_product h⟩⟩

end partial_family
end ds
