/-
Turn the color into one more graph, then reset the color condition.
-/
import .Twins
noncomputable theory
namespace ds

variables {E V Z : Type}
abbreviation two (E Z : Type) := bool × (E ⊕ Z)
def first (b : bool) (e : E) : two E Z := (b,sum.inl e)
def second (b : bool) (z : Z) : two E Z := (b,sum.inr z)

def old_end (h : E → V) (b : bool) : E ⊕ Z → V ⊕ bool
| (sum.inl e) := sum.inl (h e)
| (sum.inr z) := sum.inr b

def old_graph (Z : Type) (g : graph E V) : graph (two E Z) (V ⊕ bool) :=
{ root := sum.inl g.root,
  lo := λ p, old_end g.lo ff p.2,
  hi := λ p, old_end g.hi tt p.2,
  sep := begin
    intros p h, cases p with b q, cases q with e z,
    { exact g.sep e (sum.inl.inj h) }, { exact bool.ff_ne_tt (sum.inr.inj h) }
  end }

def new_graph (E V Z : Type) : graph (two E Z) (V ⊕ bool) :=
  ⟨sum.inr ff, λ _,sum.inr ff, λ _,sum.inr tt, λ e h,bool.ff_ne_tt (sum.inr.inj h)⟩

def old_twins (Z : Type) (g : graph E V) : twins g (old_graph Z g) :=
⟨first,sum.inl,λ b c e f h,⟨congr_arg prod.fst h,by have t := congr_arg prod.snd h; exact sum.inl.inj t⟩,
  λ x y h,sum.inl.inj h,rfl,λ _ _,rfl,λ _ _,rfl⟩

def new_twins (E V Z : Type) : twins (parallel Z) (new_graph E V Z) :=
⟨second,sum.inr,λ b c e f h,⟨congr_arg prod.fst h,by have t := congr_arg prod.snd h; exact sum.inr.inj t⟩,
  λ x y h,sum.inr.inj h,rfl,λ _ _,rfl,λ _ _,rfl⟩

namespace system
variables {I : Type} (H : system I)

def add_edge (b : bool) (w : I → H.E) (z : H.Z) : option I → two H.E H.Z
| none := second b z
| (some i) := first b (w i)

def add_graph : option I → graph (two H.E H.Z) (H.V ⊕ bool)
| none := new_graph H.E H.V H.Z
| (some i) := old_graph H.Z (H.g i)

def add : system (option I) :=
{ E := two H.E H.Z,
  V := H.V ⊕ bool,
  Z := bool,
  fi := H.fi.opt,
  fe := listed_bool.prod (H.fe.sum H.fz),
  fv := H.fv.sum listed_bool,
  fz := listed_bool,
  g := H.add_graph,
  row := λ u b, ∃ w z, H.row w z ∧ u = H.add_edge b w z,
  ex := begin
    cases H.ex with w hw, cases hw with z hz,
    exact ⟨H.add_edge ff w z,ff,w,z,hz,rfl⟩
  end }

lemma fixed_color (b : bool) (w : I → H.E) (z : H.Z) (a : option I) :
  (H.add_edge b w z a).1 = b := by cases a; refl

lemma add_P (p : H.P) : H.add.P :=
begin
  split,
  { intros i j ne, cases i with i; cases j with j,
    { exact false.elim (ne rfl) },
    { apply (new_twins H.E H.V H.Z).pair (old_twins H.Z (H.g j)) (p.2 j).flip,
      intros e f h, cases h with u h, cases h with b h, cases h with m h,
      cases m with w m, cases m with z m, cases m with hw eq, subst u,
      exact ⟨b,z,w j,⟨w,hw,rfl⟩,h.1.symm,h.2.symm⟩ },
    { apply (old_twins H.Z (H.g i)).pair (new_twins H.E H.V H.Z) (p.2 i),
      intros e f h, cases h with u h, cases h with b h, cases h with m h,
      cases m with w m, cases m with z m, cases m with hw eq, subst u,
      exact ⟨b,w i,z,⟨w,hw,rfl⟩,h.1.symm,h.2.symm⟩ },
    { apply (old_twins H.Z (H.g i)).pair (old_twins H.Z (H.g j))
         (p.1 i j (λ h,ne (congr_arg some h))),
      intros e f h, cases h with u h, cases h with b h, cases h with m h,
      cases m with w m, cases m with z m, cases m with hw eq, subst u,
      exact ⟨b,w i,w j,⟨w,z,hw,rfl,rfl⟩,h.1.symm,h.2.symm⟩ } },
  { intro i,
    have fix : ∀ e b, H.add.color i e b → e.1 = b,
    { intros e b h, cases h with u h, cases h with m h, cases m with w m,
      cases m with z m, cases m with hw eq, subst u, subst e, exact H.fixed_color b w z i },
    intros d sub st e b h, cases st.2 _ _ h _ (parallel_hit _ _ ff) with c hc,
    exact hc.2.1 ((fix e c (sub _ _ hc.1)).symm.trans (fix e b (sub _ _ h))) }
end

end system
end ds
namespace ds
namespace system
variables {I : Type} (H : system I)

lemma add_R (p : H.R) (q : H.all_colors) : H.add.R :=
begin
  apply H.add.rooted_of_moves,
  intros u b h i, cases h with w h, cases h with z h, cases h with hw eq, subst u,
  cases i with i,
  { have good : (parallel H.Z).rooted (H.row w),
    { refine ⟨⟨z,hw,parallel_hit _ _ _⟩,_⟩,
      intros y hy x hx nx, cases q _ _ hy with t ht,
      exact ⟨t,ht.1,ht.2,parallel_hit _ _ _⟩ },
    apply (new_twins H.E H.V H.Z).rooted b good _ hw,
    intros y hy, refine ⟨H.add_edge b w y,⟨w,y,hy,rfl⟩,_,rfl⟩,
    intros j ne, cases j, { exact false.elim (ne rfl) }, { refl } },
  { apply (old_twins H.Z (H.g i)).rooted b (p _ _ hw i) _ (H.in_fiber hw i),
    intros e he, cases he with v hv,
    refine ⟨H.add_edge b v z,⟨v,z,hv.1,rfl⟩,_,congr_arg (first b) hv.2.2⟩,
    intros j ne, cases j with j,
    { refl },
    { exact congr_arg (first b) (hv.2.1 j (λ h,ne (congr_arg some h))) } }
end

lemma add_C : H.add.C 0 :=
begin
  intros u b h l size, cases h with w h, cases h with z h,
  have ne : bnot b ≠ b := by cases b; intro eq; cases eq,
  refine ⟨H.add_edge (bnot b) w z,bnot b,⟨w,z,h.1,rfl⟩,ne,_⟩,
  intros i hi, cases l with a l,
  { cases hi },
  { exact false.elim (nat.not_succ_le_zero _ size) }
end

lemma add_good (p : H.R) (h : H.P) (q : H.all_colors) : H.add.good 0 :=
  ⟨H.add_R p q,H.add_P h,H.add_C⟩

def zero : system empty :=
{ E := empty,
  V := empty,
  Z := bool,
  fi := listed_empty,
  fe := listed_empty,
  fv := listed_empty,
  fz := listed_bool,
  g := λ x, empty.rec _ x,
  row := λ _ _, true,
  ex := ⟨id,ff,trivial⟩ }

lemma zero_good : zero.good 0 :=
begin
  refine ⟨_,⟨_,_⟩,_⟩,
  { intros w z hw i, cases i },
  { intros i, cases i },
  { intros i, cases i },
  { intros w z hw l size, refine ⟨w,bnot z,trivial,_,λ i hi,rfl⟩,
    cases z; intro he; cases he }
end

end system
end ds
