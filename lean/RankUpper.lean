/-
Grouping positions yields (DS_k(F)+1)(DS_l(G)+1) > DS_q(F ⊗ G)
whenever k*l ≤ q. There is no alphabet hypothesis.
-/
import .ThinBlocks
noncomputable theory
namespace ds
namespace rank
variables {D R : Type} {k l m a b n q : ℕ} {F G : family}

lemma extract (d : bound F k a) (high : k*l ≤ q)
  (J : shatters (F.product G) q m) (cost : a.succ*n ≤ m) :
  shatters G l n :=
begin
  cases J with D h,cases h with p h,cases h with R h,cases h with r h,
  cases h with shape c,cases shape with s hs,rw ←hs.2.2 at cost,
  let f := F.trace (λ i,(p i).1) (λ x,(r x).1),
  let g := G.trace (λ i,(p i).2) (λ x,(r x).2),
  cases @blocks D R k a n F (λ i,(p i).1) (λ x,(r x).1) d c.1 c.2.1 s hs.1 cost with u hu,
  cases hu with S hu, cases hu with su hu, cases hu with lu hu,
  cases hu.2.1 with z hz,
  let I := {i : D // i ∈ u}, let E := {x : R // S x},
  refine ⟨I,λ i,(p i.val).2,E,λ x,(r x.val).2,lu ▸ su.elements,
           c.1.sub S,⟨⟨z,hz⟩⟩,_⟩,
  intros x i,
  have hi := hu.2.2.1 i.val i.property,
  apply project (c.2.2 x.val i.val) high hi.1,
  intros xy he,cases he with y hy,
  have off : same_off i.val (f y) (f x.val) :=
    λ j ne,congr_arg prod.fst (hy.1 j ne),
  have sy := hi.2 x.val y x.property off,
  refine ⟨⟨y,sy,congr_arg prod.fst hy.2⟩,⟨y,sy⟩,_,congr_arg prod.snd hy.2⟩,
  intros j ne, exact congr_arg prod.snd (hy.1 j.val (λ e,ne (subtype.eq e)))
end

theorem upper (d : bound F k a) (e : bound G l b) (high : k*l ≤ q)
  (J : shatters (F.product G) q m) : m < a.succ*b.succ :=
begin
  by_contra ng,
  exact nat.not_succ_le_self _ (e _ (extract d high J (le_of_not_gt ng)))
end

end rank
open rank

theorem rank_upper :
 (∀ (F G : family) (k l q a b m : ℕ),0 < k → 0 < l → k*l ≤ q →
     bound F k a → bound G l b → shatters (F.product G) q m →
       m < (a+1)*(b+1)) ∧
 (∀ (F G : family) (k l q : ℕ),0 < k → 0 < l → k*l ≤ q →
      bound F k 1 → bound G l 1 → bound (F.product G) q 3) :=
begin
  refine ⟨λ F G k l q a b m hk hl h d e j,rank.upper d e h j,_⟩,
  intros F G k l q hk hl h d e m j,
  exact nat.le_of_lt_succ (rank.upper d e h j)
end

end ds
