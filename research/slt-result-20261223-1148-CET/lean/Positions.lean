/-
Group positions by their tag or slot name. Each participant contributes
one private position, a tag in every eligible block, and (except for the
distinguished participant) one slot in each such block.
-/
import .Responses
noncomputable theory
namespace ds
local attribute [instance] classical.prop_decidable
variables {I J : Type} {s : J} {l : list J} {k : J → ℕ}

lemma size_sigma (D : J → Type) {m : J → ℕ} (u : simple l) (e : ∀ j,j ∈ l)
  (d : ∀ j,size (D j) (m j)) : size (sigma D) (total l m) :=
begin
  have aux : ∀ t : list J, simple t →
    ∃ w : list (sigma D), simple w ∧ w.length = total t m ∧
       ∀ x : sigma D,x ∈ w ↔ x.fst ∈ t,
  { intro t, induction t with a t ih,
    { exact λ _,⟨[],trivial,rfl,λ _,iff.rfl⟩ },
    { intro h, rw simple at h, cases ih h.2 with w hw, cases d a with g hg,
      let f : D a → sigma D := λ y,⟨a,y⟩,
      have inj : function.injective f := λ x y eq,eq_of_heq (sigma.mk.inj eq).2,
      refine ⟨g.map f ++ w,_,_,_⟩,
      { apply (hg.1.map inj).append hw.1,
        intros x hx hy, cases from_map hx with y hyy, rw ←hyy.2 at hy,
        exact h.1 ((hw.2.2 _).1 hy) },
      { rw [list.length_append,list.length_map,hg.2.2,hw.2.1,total] },
      { intro x, rw [list.mem_append,hw.2.2,list.mem_cons_iff], split,
        { intro hx, cases hx with left right,
          { cases from_map left with y hy, rw ←hy.2, exact or.inl rfl },
          { exact or.inr right } },
        { intro hx, cases hx with left right,
          { cases x with j y, change j = a at left, subst j,
            exact or.inl (memmap f (hg.2.1 y)) },
          { exact or.inr right } } } } },
  cases aux l u with w hw,
  exact ⟨w,hw.1,λ x,(hw.2.2 x).2 (e x.fst),hw.2.1⟩
end

abbreviation channels (s j : J) := {b : bool // b = ff ∨ j ≠ s}

abbreviation cell (A : I → J → Prop) (s j : J) :=
  {i : I // A i j} × channels s j

abbreviation position (A : I → J → Prop) (s : J) :=
  Σ j : J, option (cell A s j)

lemma size_channels (s j : J) : size (channels s j) (if j = s then 1 else 2) :=
begin
  by_cases eq : j = s,
  { rw if_pos eq, apply size_unit.of_bij (λ _,(⟨ff,or.inl rfl⟩ : channels s j)),
    { intros a b h, cases a, cases b, refl },
    { intro b, exact ⟨(),subtype.eq (or.resolve_right b.property (λ h,h eq)).symm⟩ } },
  { rw if_neg eq, apply size_bool.of_bij (λ b,(⟨b,or.inr eq⟩ : channels s j)),
    { intros a b h, exact congr_arg subtype.val h },
    { intro b, exact ⟨b.val,subtype.eq rfl⟩ } }
end

lemma size_position {A : I → J → Prop} (h : covers s l)
  (d : ∀ j,size {i : I // A i j} (k j)) : size (position A s) (many_max k s l) :=
begin
  let m := λ j,k j * (if j = s then 1 else 2) + 1,
  have hs : m s = k s+1 := by dsimp only [m]; rw [if_pos rfl,nat.mul_one],
  have hl : total l m = total l (λ j,k j * 2 + 1),
  { apply total_eq, intros j hj,
    have ne : j ≠ s := λ e,h.2.1 (e ▸ hj), dsimp only [m], rw if_neg ne },
  have eq : many_max k s l = total (s::l) m :=
    by rw [many_max,total,hs,hl,nat.add_comm],
  rw eq, exact size_sigma _ ⟨h.2.1,h.1⟩ h.2.2 (λ j, ((d j).prod (size_channels s j)).opt)
end

end ds
