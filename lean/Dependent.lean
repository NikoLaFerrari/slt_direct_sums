/-
Finite dependent sums and products and replacement of a single entry.
-/
import .Top
noncomputable theory
namespace ds
local attribute [instance] classical.prop_decidable
variables {J : Type} {X : J → Type} {j k : J}

def dput (u : Π t, X t) (j : J) (v : X j) : Π t, X t :=
  λ t, if h : j = t then h.rec_on v else u t

lemma dput_self (u : Π t, X t) (j : J) (v : X j) : dput u j v j = v :=
  by unfold dput; rw dif_pos rfl

lemma dput_ne (u : Π t, X t) (v : X j) (ne : k ≠ j) : dput u j v k = u k :=
  dif_neg ne.symm

lemma listed.sigma (f : listed J) (h : ∀ j, listed (X j)) : listed (sigma X) :=
begin
  cases f.size with n hn, cases hn with l hl,
  let m := λ j,classical.some (h j).size,
  exact (size_sigma X hl.1 hl.2.1 (show ∀ j,size (X j) (m j),
    from λ j,classical.some_spec (h j).size)).finite
end

lemma listed.pi (f : listed J) (h : ∀ j, listed (X j)) : listed (Π j, X j) :=
begin
  by_cases ne : nonempty (Π j,X j),
  { let base := classical.choice ne,
    let g : (J → sigma X) → Π j,X j := λ v j,
      if e : (v j).fst = j then e.rec_on (v j).snd else base j,
    apply (f.funspace (f.sigma h)).surj g, intro x,
    refine ⟨λ j,⟨j,x j⟩,_⟩, funext j,
    dsimp only [g], rw dif_pos rfl },
  { exact ⟨[],λ x,false.elim (ne ⟨x⟩)⟩ }
end

lemma tensor_finite {F : J → family} (f : listed J) (h : ∀ j, (F j).finite) :
  (tensor F).finite :=
  ⟨f.pi (λ j,(h j).1),f.pi (λ j,(h j).2.1),f.pi (λ j,(h j).2.2)⟩

lemma tensor_anchor {F : J → family} (h : ∀ j,anchor (F j)) :
  anchor (tensor F) :=
begin
  refine ⟨λ j,classical.some (h j),_⟩, intros u v, funext j,
  exact classical.some_spec (h j) _ _
end

end ds
