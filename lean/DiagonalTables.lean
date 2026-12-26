/-
Selection and menu sizes for one stage, conditional only on the finite
diagonal coloring lemma on a prescribed set of marks. No Ramsey host,
digraph existence, or topological argument is assumed in the logic.
-/
import .ListRelations
noncomputable theory
namespace ds
namespace symbols
local attribute [instance] classical.prop_decidable
variables {A W X K T : Type}

/-- Each ordered site pair and each mark restriction has a single
public color rule. A separate finite relation table is used for each
pair of configurations. -/
def system (K : Type) (x : A → T → W → X) :=
  ∃ (color : test T W → X → X → K)
    (table : test T W → A → A → K → W → W → Prop),
   (∀ d a b k,one_way (table d a b k)) ∧
   ∀ (I L : Type) (o : I), listed I →
   ∀ (f : W → W) (S : list W), (∀ w,f w ∈ S) →
   ∀ (t : I → T) (a : I → A) (lab : I → W → L) (query : I → X),
    let R := λ i j,table (t i,t j,f) (a i) (a j)
                         (color (t i,t j,f) (query i) (query j)) in
    (∀ mark : I → W, (∀ i,query i = x (a i) (t i) (mark i)) →
       admits S lab R (λ i,lab i (f (mark i)))) ∧
    ∀ l : list (I → L), simple l → (∀ v ∈ l,admits S lab R v) →
       l.length ≤ S.length

lemma compile (w₀ : W) {x : A → T → W → X} (h : ∀ d : test T W,reads K x d) :
  system K x :=
begin
  let c := λ d,classical.some (h d),
  let tab := λ d a b,classical.some (classical.some_spec (h d) a b),
  have ok : ∀ d a b, (∀ k,one_way (tab d a b k)) ∧
              ∀ u v,tab d a b (c d (x a d.1 u) (x b d.2.1 v)) (d.2.2 u) (d.2.2 v) :=
     λ d a b,classical.some_spec (classical.some_spec (h d) a b),
  refine ⟨c,tab,λ d a b,(ok d a b).1,_⟩,
  intros I L o hi f S hs t a lab query, dsimp only, split,
  { intros z hz, refine ⟨λ i,f (z i),_,λ i,hs _,λ i,rfl⟩,
    intros i j ij,rw [hz i,hz j],exact (ok (t i,t j,f) (a i) (a j)).2 (z i) (z j) },
  { exact list_bound (λ i j ij,(ok (t i,t j,f) (a i) (a j)).1 _) hi o w₀ S lab }
end
end symbols

open symbols

/-- All the public symbols can be chosen for an arbitrary finite palette
P. A competing P-coloring simultaneously becomes constant on all marks
at every site with its actual predecessor arrays held fixed. The same
symbols support the decoder for arbitrary products, including repeats. -/
theorem diagonal_tables {T W P K : Type} (R : T → T → Prop)
  (sites : listed T) (marks : listed W) (o : W) (k₀ : K) (small : listed K)
  (asym : ∀ i j,R i j → ¬R j i) (hyp : two_palettes W K) (fp : listed P) :
  ∃ A X : Type,listed A ∧ nonempty A ∧ listed X ∧
  ∃ x : A → T → W → X, selects R P x ∧ symbols.system K x :=
begin
  cases selection R sites marks o k₀ asym hyp fp with A h, cases h with X h,
  cases h with u h,cases h with b h,cases h with v h,cases h with x hx,
  exact ⟨A,X,u,b,v,x,hx.1,compile o hx.2⟩
end

end ds
