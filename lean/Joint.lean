/-
Align all block fields across the participants and give each color one
private position. All moves below are literal changes of product labels.
-/
import .Positions
noncomputable theory
namespace ds
local attribute [instance] classical.prop_decidable
namespace system
variables {I J : Type} {H : system I} {A : I → J → Prop} {s : J}

def valid (A : I → J → Prop) (s : J) (u : H.table J) :=
  ∀ i, fair (A i) s (tags u i) (slots u i)

def ask (A : I → J → Prop) (s : J) : position A s → J → site I J
| ⟨p,none⟩ j := if j = p then site.color else site.fixed
| ⟨p,some (i,b)⟩ j := site.field i.val b.val p

def print_at (A : I → J → Prop) (s : J) (u : H.table J) (x : position A s) :=
  λ j,H.read_hand (λ i,A i j) (u j) (ask A s x j)

lemma first_table (H : system I) (r : H.R) (A : I → J → Prop) (s : J) :
  ∃ u : H.table J, valid A s u :=
begin
  cases H.all_roots r with w hw, cases hw with z hz,
  let u := λ j : J,H.root_hand j hz.2 ⟨z,hz.1⟩ (λ _,tt),
  refine ⟨u,_⟩, intro i, refine ⟨_,_,_,_⟩,
  { intros j p a eq, have e : j = p := option.some.inj eq, exact e ▸ a },
  { intros j p a eq, change (none : option J) = some p at eq, cases eq },
  { intros j k a b eq, exact option.some.inj eq },
  { intros j k p a b eq, change (none : option J) = some p at eq, cases eq }
end

variables {u : H.table J}

lemma color_response (c : H.all_colors) (h : valid A s u) (p : J) :
  ∃ v,valid A s v ∧ move (print_at A s u) (print_at A s v) ⟨p,none⟩ :=
begin
  cases (u p).hue_move c with t ht,
  let v := put u p t,
  have eq : ∀ j,(v j).c = (u j).c,
  { intro j, dsimp only [v], by_cases e : j = p,
    { subst j, rw put_self, exact ht.2 },
    { rw put_ne _ _ e } },
  refine ⟨v,_,_,_⟩,
  { intro i, have d : tags v i = tags u i :=
      funext (λ j,by unfold tags; rw eq j),
    have e : slots v i = slots u i := funext (λ j,by unfold slots; rw eq j),
    rw [d,e], exact h i },
  { intro e, have w := congr_fun e p, unfold print_at at w,
    rw [ask,if_pos rfl,read_hand,read_hand] at w, dsimp only [v] at w,
    rw put_self at w, exact ht.1 (sum.inl.inj w) },
  { intros x ne, funext j, unfold print_at, cases x with k cell, cases cell with b,
    { have np : k ≠ p := λ e,ne (by subst k; refl),
      rw ask, by_cases e : j = p,
      { subst j, rw [if_neg np.symm,read_hand,read_hand] },
      { dsimp only [v], rw put_ne _ _ e } },
    { cases b with i b, rw [ask,read_hand,read_hand,eq j] } }
end

lemma read_step {j p : J} {i : I} {b : bool} {v : H.hand J}
  (h : hand_step (u j) v i b p) (e : A i j) :
  H.read_hand (λ k,A k j) v (site.field i b p) ≠
    H.read_hand (λ k,A k j) (u j) (site.field i b p) :=
  λ eq,h.2.2.1 ((@mark_eq I J H (λ k,A k j) v (u j) i e b p).1 eq)

lemma field_response {p : J} (i : {i // A i p}) (b : channels s p)
  (h : valid A s u) (d : responds (A i.val) s u i.val b.val p) :
  ∃ v,valid A s v ∧ move (print_at A s u) (print_at A s v) ⟨p,some (i,b)⟩ :=
begin
  cases d with v hv, refine ⟨v,_,_,_⟩,
  { intro k, by_cases e : k = i.val, { subst k, exact hv.1 },
    have old : ∀ j,(v j).c k = (u j).c k,
    { intro j, cases hv.2.1 j with left right,
      { rw left }, { exact right.2.1 k e } },
    have w : tags v k = tags u k := funext (λ j,by unfold tags; rw old j),
    have y : slots v k = slots u k := funext (λ j,by unfold slots; rw old j),
    rw [w,y], exact h k },
  { intro e, cases hv.2.2 with j hj, have he := congr_fun e j, exact read_step hj.2 hj.1 he },
  { intros x ne, funext j, unfold print_at, cases hv.2.1 j with eq step,
    { rw eq },
    cases x with k y, cases y with ib,
    { rw ask, by_cases e : j = k,
      { rw [if_pos e,read_hand,read_hand,step.1] },
      { rw [if_neg e,read_hand,read_hand] } },
    { cases ib with x y, rw [ask,read_hand,read_hand],
      by_cases e : x.val = i.val,
      { rw e, have off : y.val ≠ b.val ∨ k ≠ p,
        { by_cases t : k = p,
          { subst k, left, intro eq,
            have ex : x = i := subtype.eq e, have ey : y = b := subtype.eq eq,
            subst x, subst y, exact ne rfl },
          { exact or.inr t } },
        rw step.2.2.2 _ _ off },
      { rw step.2.1 _ e } } }
end

end system
end ds

namespace ds
noncomputable theory
namespace system
variables {I J : Type} {H : system I} {A : I → J → Prop} {s : J}

lemma tensor_cube (f : listed J) (r : H.R) (c : H.all_colors) (all : ∀ i,A i s) :
  cube (λ u : {u : H.table J // valid A s u}, print_at A s u.val) :=
begin
  cases H.first_table r A s with u hu,
  refine ⟨(f.funspace (H.listed_hand f)).sub _,⟨⟨u,hu⟩⟩,_⟩,
  intros t x, cases x with p q, cases q with g,
  { cases color_response c t.property p with v hv, exact ⟨⟨v,hv.1⟩,hv.2⟩ },
  { cases g with i b,
    have d : responds (A i.val) s t.val i.val b.val p,
    { cases b with b hb, cases b,
      { exact tag_response r f (t.property _) i.property },
      { exact slot_response f (t.property _) (all _) i.property
          (or.resolve_left hb (by intro eq; cases eq)) } },
    cases field_response i b t.property d with v hv, exact ⟨⟨v,hv.1⟩,hv.2⟩ }
end

def boards (H : system I) (A : I → J → Prop) : J → family :=
  λ j,H.board J (λ i,A i j)

theorem boards_shatter {l : list J} {k : J → ℕ}
  (h : covers s l) (d : ∀ j,size {i : I // A i j} (k j))
  (r : H.R) (c : H.all_colors) (all : ∀ i,A i s) :
  (tensor (H.boards A)).shatters (many_max k s l) :=
  ⟨position A s, ask A s, {u : H.table J // valid A s u}, λ t,t.val,
    size_position h d,tensor_cube h.enum.finite r c all⟩

end system
end ds
