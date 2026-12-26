/-
Finite traces are compared by equality of entries within each column.
The comparison is preserved by products with any choice of partners.
-/
import .Enumeration
noncomputable theory
namespace ds
variables {D R J : Type} {F G K : family} {m : ℕ}

def simulates (G F : family) : Prop :=
  ∀ (D R : Type) (q : D → F.X) (r : R → F.H), listed D → listed R →
    ∃ (q' : D → G.X) (r' : R → G.H),
     ∀ x y i, F.val (r x) (q i) = F.val (r y) (q i) ↔
              G.val (r' x) (q' i) = G.val (r' y) (q' i)

lemma simulates.self (F : family) : simulates F F :=
  λ D R q r _ _,⟨q,r,λ _ _ _,iff.rfl⟩

lemma simulates.trans (h : simulates K G) (p : simulates G F) : simulates K F :=
begin
  intros D R q r d f, cases p D R q r d f with u w, cases w with v w,
  cases h D R u v d f with a b, cases b with c b,
  exact ⟨a,c,λ x y i,(w x y i).trans (b x y i)⟩
end

lemma simulates.shatters (h : simulates G F) (w : F.shatters m) : G.shatters m :=
begin
  cases w with D w, cases w with q w, cases w with R w, cases w with r w,
  cases h D R q r w.1.finite w.2.1 with u b, cases b with v b,
  exact ⟨D,u,R,v,w.1,w.2.bijective_labels b⟩
end

lemma simulates.at_most (h : simulates G F) (d : G.at_most m) : F.at_most m :=
  λ n e,d n (h.shatters e)

lemma simulates.tensor {A B : J → family} (h : ∀ j,simulates (B j) (A j)) :
    simulates (tensor B) (tensor A) :=
begin
  intros D R q r d f,
  have hs := λ j, h j D R (λ i,q i j) (λ x,r x j) d f,
  cases classical.axiom_of_choice hs with p hp,
  cases classical.axiom_of_choice hp with w hw,
  refine ⟨λ i j,p j i,λ x j,w j x,_⟩,
  intros x y i, split,
  { intro e, funext j, have s := congr_fun e j, exact (hw j x y i).1 s },
  { intro e, funext j, have s := congr_fun e j, exact (hw j x y i).2 s }
end

lemma simulates.product {A B : family} (h : simulates F G) (k : simulates A B) :
  simulates (F.product A) (G.product B) :=
begin
  intros D R q r d f,
  cases h D R (λ i,(q i).1) (λ x,(r x).1) d f with p e, cases e with u e,
  cases k D R (λ i,(q i).2) (λ x,(r x).2) d f with a b, cases b with v b,
  refine ⟨λ i,(p i,a i),λ x,(u x,v x),_⟩,
  intros x y i, split,
  { intro s, exact paired_eq ((e x y i).1 (congr_arg prod.fst s))
      ((b x y i).1 (congr_arg prod.snd s)) },
  { intro s, exact paired_eq ((e x y i).2 (congr_arg prod.fst s))
      ((b x y i).2 (congr_arg prod.snd s)) }
end

end ds
