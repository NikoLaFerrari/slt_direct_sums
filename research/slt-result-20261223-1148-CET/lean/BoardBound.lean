/-
Count retained positions by injecting them into the active blocks
plus one extra point. The extra point accounts for the color or
the unique complete tag-slot pair.
-/
import .Survey
noncomputable theory
namespace ds
open site
local attribute [instance] classical.prop_decidable
variables {D R I J : Type} {H : system I} {A : I → Prop}
variables {q : D → site I J} {r : R → H.hand J}

def fee (q : D → site I J) : site I J → option I
| (field i ff _) := if both q i then none else some i
| (field i tt _) := some i
| site.color := none
| site.fixed := none

namespace study

lemma charge_tag (h : study H A q r) (p : H.P) {i : I} {j : J}
  (u : used q (field i ff j)) {x : site I J}
  (v : used q x) (eq : fee q (field i ff j) = fee q x) : field i ff j = x :=
begin
  rw fee at eq, cases x with k b t,
  { cases b,
    { rw fee at eq, have ik : i = k,
      { by_cases bi : both q i; by_cases bk : both q k,
        { exact h.one_pair p bi bk },
        { rw [if_pos bi,if_neg bk] at eq, cases eq },
        { rw [if_neg bi,if_pos bk] at eq, cases eq },
        { rw [if_neg bi,if_neg bk] at eq, exact option.some.inj eq } },
      subst k, exact congr_arg (field i ff) (h.unique u v) },
    { rw fee at eq, by_cases bi : both q i,
      { rw if_pos bi at eq, cases eq },
      { rw if_neg bi at eq, have e := option.some.inj eq, subst k,
        exact false.elim (bi ⟨⟨j,u⟩,t,v⟩) } } },
  { rw fee at eq, by_cases bi : both q i,
    { exact false.elim (h.no_color p bi v) },
    { rw if_neg bi at eq, cases eq } },
  { exact false.elim (h.not_fixed v) }
end

lemma fee_inj (h : study H A q r) (p : H.P) : function.injective (fee q ∘ q) :=
begin
  intros x y he, apply cube.injective h,
  have aux : ∀ a b, used q a → used q b → fee q a = fee q b → a = b,
  { intros a b u v eq, cases a with i f t,
    { cases f, { exact h.charge_tag p u v eq },
      cases b with j g w,
      { cases g,
        { exact (h.charge_tag p v u eq.symm).symm },
        { have e : i = j := option.some.inj eq, subst j,
          exact congr_arg (field i tt) (h.unique u v) } },
      { cases eq }, { exact false.elim (h.not_fixed v) } },
    { cases b with j g w,
      { cases g,
        { exact (h.charge_tag p v u eq.symm).symm },
        { cases eq } },
      { refl }, { exact false.elim (h.not_fixed v) } },
    { exact false.elim (h.not_fixed u) } },
  exact aux _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ he
end

lemma fee_real (h : study H A q r) (x : D) :
  ∃ u : option {i // A i}, option.map subtype.val u = (fee q ∘ q) x :=
begin
  have aux : ∀ a, used q a → ∃ u : option {i // A i}, option.map subtype.val u = fee q a,
  { intros a ha, cases a with i b j,
    { cases b,
      { rw fee, by_cases m : both q i,
        { rw if_pos m, exact ⟨none,rfl⟩ },
        { rw if_neg m, exact ⟨some ⟨i,h.real ha⟩,rfl⟩ } },
      { exact ⟨some ⟨i,h.real ha⟩,rfl⟩ } },
    { exact ⟨none,rfl⟩ }, { exact ⟨none,rfl⟩ } },
  exact aux _ ⟨x,rfl⟩
end

end study

theorem board_upper {k : ℕ} (d : size {i : I // A i} k) (p : H.P) :
  (H.board J A).at_most (k+1) :=
begin
  intros m c, cases c with D c, cases c with q c, cases c with R c, cases c with r c,
  have h : study H A q r := c.2,
  let f : D → option {i // A i} := λ x,classical.some (h.fee_real x),
  have spec : ∀ x,option.map subtype.val (f x) = (fee q ∘ q) x :=
    λ x,classical.some_spec (h.fee_real x),
  apply c.1.le d.opt f, intros x y eq, apply h.fee_inj p, rw [←spec x,←spec y,eq]
end

theorem board_dim {k : ℕ} (a : J) (d : size {i : I // A i} k) 
  (h : H.R) (p : H.P) (c : H.all_colors) : (H.board J A).dim (k+1) :=
  ⟨H.board_lower a h c d,board_upper d p⟩

end ds
