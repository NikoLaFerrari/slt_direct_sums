/-
Regroup a dependent product into one factor and the product of the
others. This is valid even if the remaining index type is empty.
-/
import .SplitTotal
noncomputable theory
namespace ds
local attribute [instance] classical.prop_decidable
variables {J : Type} {s : J} {F : J → family} {m : ℕ}

abbreviation rest (s : J) := {j : J // j ≠ s}

def others (F : J → family) (s : J) : rest s → family := λ j, F j.val

def separate (s : J) {X : J → Type} (x : Π j,X j) :
  X s × (Π j : rest s,X j.val) := (x s,λ j, x j.val)

lemma separate_surj (s : J) (X : J → Type) :
  function.surjective (@separate J s X) :=
begin
  intro b, cases b with p q,
  let f : Π j, X j := λ j,if e : j = s then e.symm.rec_on p else q ⟨j,e⟩,
  refine ⟨f,_⟩, apply paired_eq,
  { dsimp only [f], rw dif_pos rfl },
  { funext j, cases j with j e, dsimp only [f], rw dif_neg e }
end

def divided (F : J → family) (s : J) := (F s).product (tensor (others F s))

lemma separate_eq (F : J → family) (s : J) (x y : (tensor F).H) (i : (tensor F).X) :
  (tensor F).val x i = (tensor F).val y i ↔
  (divided F s).val (separate s x) (separate s i) =
  (divided F s).val (separate s y) (separate s i) :=
begin
  split,
  { intro eq, apply paired_eq,
    { have e := congr_fun eq s, exact e },
    { funext j, have e := congr_fun eq j.val, exact e } },
  { intro eq, funext j, by_cases e : j = s,
    { subst j, have u := congr_arg prod.fst eq, exact u },
    { have u := congr_arg prod.snd eq, have v := congr_fun u (⟨j,e⟩ : rest s), exact v } }
end

lemma separate_cube (s : J) (F : J → family) (m : ℕ) :
  (tensor F).shatters m ↔ (divided F s).shatters m :=
begin
  split,
  { intro c, cases c with D c, cases c with q c, cases c with R c, cases c with r c,
    exact ⟨D,λ i,separate s (q i),R,λ x,separate s (r x),c.1,
      c.2.bijective_labels (λ x y i,separate_eq F s (r x) (r y) (q i))⟩ },
  { intro c, cases c with D c, cases c with q c, cases c with R c, cases c with r c,
    let a := separate_surj s (λ j,(F j).X), let b := separate_surj s (λ j,(F j).H),
    let f := λ i,classical.some (a (q i)), let g := λ x,classical.some (b (r x)),
    have ef : ∀ i,separate s (f i) = q i := λ i,classical.some_spec (a (q i)),
    have eg : ∀ x,separate s (g x) = r x := λ x,classical.some_spec (b (r x)),
    refine ⟨D,f,R,g,c.1,c.2.bijective_labels _⟩,
    intros x y i, unfold family.trace,
    rw [separate_eq F s (g x) (g y) (f i),ef,eg,eg] }
end

lemma separate_dim (F : J → family) (s : J) (m : ℕ) :
  (tensor F).dim m ↔ (divided F s).dim m :=
  ⟨λ h,⟨(separate_cube s F _).1 h.1,λ n c,h.2 _ ((separate_cube s F _).2 c)⟩,
   λ h,⟨(separate_cube s F _).2 h.1,λ n c,h.2 _ ((separate_cube s F _).1 c)⟩⟩

end ds
