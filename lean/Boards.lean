/-
One family of total functions, on any chosen subset of the graph blocks.
ff indexes tags, tt indexes slots.
-/
import .Cards
noncomputable theory
namespace ds
local attribute [instance] classical.prop_decidable
variables {I J E V : Type}

inductive site (I J : Type)
| field : I → bool → J → site
| color : site
| fixed : site

open site

lemma listed_site (fi : listed I) (fj : listed J) : listed (site I J) :=
begin
  let f : (I × bool × J) ⊕ bool → site I J :=
    λ a, sum.rec_on a (λ x,field x.1 x.2.1 x.2.2) (λ b,cond b fixed color),
  apply ((fi.prod (listed_bool.prod fj)).sum listed_bool).surj f,
  intro u, cases u with i b j,
  { exact ⟨sum.inl (i,b,j),rfl⟩ },
  { exact ⟨sum.inr ff,rfl⟩ },
  { exact ⟨sum.inr tt,rfl⟩ }
end

lemma listed_card (fj : listed J) (fe : listed E) (fv : listed V) : listed (card J E V) :=
begin
  let f : (E × V × option J × option J) → card J E V :=
    λ a,⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩,
  apply (fe.prod (fv.prod (fj.opt.prod fj.opt))).surj f, intro a,
  exact ⟨(a.e,a.x,a.p,a.q),by cases a; refl⟩
end

namespace system
variables (H : system I)

structure hand (J : Type) :=
(c : I → card J H.E H.V)
(z : H.Z)
(ok : ∀ i,legal (H.g i) (c i))
(mem : H.row (λ i,(c i).e) z)

lemma listed_hand (fj : listed J) : listed (H.hand J) :=
begin
  let T := (I → card J H.E H.V) × H.Z,
  let good := λ t : T,(∀ i,legal (H.g i) (t.1 i)) ∧ H.row (λ i,(t.1 i).e) t.2,
  let f : {x : T // good x} → H.hand J :=
    λ x, ⟨x.val.1,x.val.2,x.property.1,x.property.2⟩,
  apply (((H.fi.funspace (listed_card fj H.fe H.fv)).prod H.fz).sub good).surj f,
  intro u, exact ⟨⟨(u.c,u.z),u.ok,u.mem⟩,by cases u; refl⟩
end

def read_hand (A : I → Prop) (s : H.hand J) : site I J → H.Z ⊕ option (badge J H.E H.V)
| (field i b j) := sum.inr (if A i then (s.c i).show_at (H.g i) b j else none)
| site.color := sum.inl s.z
| site.fixed := sum.inr none

def board (J : Type) (A : I → Prop) : family :=
  ⟨site I J,H.Z ⊕ option (badge J H.E H.V),H.hand J,H.read_hand A⟩

lemma board_finite (fj : listed J) (A : I → Prop) : (H.board J A).finite :=
  ⟨listed_site H.fi fj, H.fz.sum ((H.fe.prod fj.opt).sum (fj.opt.prod H.fv)).opt,
   H.listed_hand fj⟩

lemma mark_eq {A : I → Prop} {a b : H.hand J} {i : I} (ai : A i) {f : bool} {j : J} :
  H.read_hand A a (field i f j) = H.read_hand A b (field i f j) ↔
  (a.c i).show_at (H.g i) f j = (b.c i).show_at (H.g i) f j :=
begin
  rw [read_hand,read_hand,if_pos ai,if_pos ai],
  exact ⟨λ h,sum.inr.inj h,λ h,congr_arg sum.inr h⟩
end

lemma all_roots (d : H.R) : ∃ w z, H.row w z ∧ ∀ i,(H.g i).hit (w i) (H.g i).root :=
begin
  have aux : ∀ l : list I, ∃ w z, H.row w z ∧ ∀ i : I,i ∈ l → (H.g i).hit (w i) (H.g i).root,
  { intro l, induction l with a l ih,
    { cases H.ex with w hw, cases hw with z hz, exact ⟨w,z,hz,λ i hi,false.elim hi⟩ },
    { cases ih with w hw, cases hw with z hz,
      cases (d _ _ hz.1 a).1 with e he, cases he.1 with v hv, 
      refine ⟨v,z,hv.1,_⟩, intros i hi, by_cases eq : i = a,
      { subst i, rw hv.2.2, exact he.2 },
      { rw hv.2.1 i eq, exact hz.2 i (or.resolve_left hi eq) } } },
  cases H.fi with l hl, cases aux l with w hw, cases hw with z hz,
  exact ⟨w,z,hz.1,λ i,hz.2 i (hl i)⟩
end

end system
end ds
namespace ds
open site
local attribute [instance] classical.prop_decidable
namespace system
variables {I J : Type} (H : system I) {A : I → Prop} {k : ℕ}

def root_hand (a : J) {w : I → H.E} (ok : ∀ i,(H.g i).hit (w i) (H.g i).root)
  (z : {y // H.row w y}) (bits : I → bool) : H.hand J :=
{ c := λ i, ⟨w i,(H.g i).root,cond (bits i) (some a) none,none⟩,
  z := z.val,
  ok := λ i,⟨ok i,⟨λ _,rfl,λ _,rfl⟩,λ _,rfl⟩,
  mem := z.property }

lemma board_lower (a : J) (p : H.R) (c : H.all_colors)
  (d : size {i : I // A i} k) : (H.board J A).shatters (k+1) :=
begin
  cases H.all_roots p with w hw, cases hw with z hz,
  let T := {y // H.row w y}, let B := {i : I // A i},
  let X := T × (I → bool),
  let q : option B → site I J := λ u,option.cases_on u site.color (λ i,field i.val ff a),
  let r : X → H.hand J := λ x,H.root_hand a hz.2 x.1 x.2,
  refine ⟨option B,q,X,r,d.opt,(H.fz.sub _).prod (H.fi.funspace listed_bool),
     ⟨(⟨z,hz.1⟩,λ _,ff)⟩,_⟩,
  intros x i, cases i with i,
  { cases c w _ x.1.property with y hy,
    refine ⟨(⟨y,hy.1⟩,x.2),λ eq,hy.2 (sum.inl.inj eq),_⟩,
    intros j ne, cases j with j, { exact false.elim (ne rfl) }, { refl } },
  { let y : X := (x.1,put x.2 i.val (bnot (x.2 i.val))),
    refine ⟨y,_,_⟩,
    { intro eq, have e := (H.mark_eq i.property).1 eq,
      unfold card.show_at at e,
      dsimp only [r,root_hand,card.name] at e,
      rw put_self at e, cases v : x.2 i.val; rw v at e; simp at e; exact e },
    { intros j ne, cases j with j,
      { refl },
      { apply (H.mark_eq j.property).2, have t : j.val ≠ i.val :=
          λ eq,ne (congr_arg some (subtype.eq eq)),
        change ((r y).c j.val).show_at _ _ _ = ((r x).c j.val).show_at _ _ _,
        dsimp only [r,root_hand], rw put_ne _ _ t } } }
end

end system
end ds
