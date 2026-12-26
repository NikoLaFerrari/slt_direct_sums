/-
A pair of mark assignments passes the tests if disjoint predicates
on their common alphabet never produce all four binary pairs.
-/
import .Count
noncomputable theory
namespace ds
namespace marks
local attribute [instance] classical.prop_decidable
variables {W U V : Type} {x y : W → U}

def passes (x y : W → U) : Prop :=
  ∀ (A B : U → Prop), (∀ u, A u → ¬ B u) → ∀ a b c d : W,
    A (x a) → B (y a) → A (x b) → ¬ B (y b) →
    ¬ A (x c) → B (y c) → ¬ A (x d) → ¬ B (y d) → false

def matching (x y : W → U) := ∀ a b, x a = x b ↔ y a = y b

def star {V : Type} (x : W → U) (y : W → V) :=
  ∃ a b : W, ∀ w, x w = x a ∨ y w = y b

lemma passes.flip (h : passes x y) : passes y x :=
λ A B dis a b c d aa ab ba bb ca cb da db,
 h B A (λ u bu au,dis u au bu) a c b d ab aa cb ca bb ba db da

lemma matching.self (x : W → U) : matching x x := λ _ _,iff.rfl
lemma matching.flip (h : matching x y) : matching y x := λ a b,(h a b).symm
lemma matching.next {z : W → U} (h : matching x y) (k : matching y z) :
  matching x z := λ a b,(h a b).trans (k a b)

lemma star.flip (h : star x y) : star y x :=
by cases h with a h; cases h with b h; exact ⟨b,a,λ w,or.swap (h w)⟩

lemma split_pairs (a b c d : U) (ab : a ≠ b) (cd : c ≠ d) :
  ∃ B : U → Prop, B a ∧ ¬ B b ∧ ¬ (B c ↔ B d) :=
begin
  by_cases ca : c = a,
  { subst c, exact ⟨λ u,u = a,rfl,ne.symm ab,λ e,cd ((e.mp rfl).symm)⟩ },
  by_cases da : d = a,
  { subst d, exact ⟨λ u,u = a,rfl,ne.symm ab,λ e,ca (e.mpr rfl)⟩ },
  by_cases cb : c = b,
  { subst c,
    refine ⟨λ u,u = a ∨ u = d,or.inl rfl,λ h,or.elim h (ne.symm ab) cd,_⟩,
    intro e, exact or.elim (e.mpr (or.inr rfl)) (ne.symm ab) cd },
  refine ⟨λ u,u = a ∨ u = c,or.inl rfl,λ h,or.elim h (ne.symm ab) (ne.symm cb),_⟩,
  intro e, exact or.elim (e.mp (or.inr rfl)) da (ne.symm cd)
end

lemma branches (h : passes x y) {a b c d : W} (ab : x a = x b)
  (ne : y a ≠ y b) (ca : x c ≠ x a) (da : x d ≠ x a) : y c = y d :=
begin
  by_contra cd,
  cases split_pairs _ _ _ _ ne cd with B hb,
  have no : ∀ s t : W, B (y s) → ¬B (y t) → x s ≠ x a → x t ≠ x a → false,
  { intros s t bs bt xs xt, by_cases ha : B (x a),
    { exact h (λ u,u = x a) (λ u,¬B u) (λ u e k,k (e.symm ▸ ha)) b a t s
        ab.symm hb.2.1 rfl (λ q,q hb.1) xt bt xs (λ q,q bs) },
    { exact h (λ u,u = x a) B (λ u e k,ha (e ▸ k)) a b s t
        rfl hb.1 ab.symm hb.2.1 xs bs xt bt } },
  apply hb.2.2, split,
  { intro hc, by_contra hd, exact no c d hc hd ca da },
  { intro hd, by_contra hc, exact no d c hd hc da ca }
end

lemma star_of_branch (h : passes x y) {a b : W} (ab : x a = x b) (ne : y a ≠ y b) :
  star x y :=
begin
  by_cases out : ∃ c,x c ≠ x a,
  { cases out with c hc, refine ⟨a,c,_⟩, intro w,
    by_cases hw : x w = x a,
    { exact or.inl hw }, { exact or.inr (branches h ab ne hw hc) } },
  { exact ⟨a,b,λ w,or.inl (classical.by_contradiction (λ hn,out ⟨w,hn⟩))⟩ }
end

theorem alternatives (h : passes x y) (hn : ¬ matching x y) : star x y :=
begin
  by_contra bad, apply hn, intros a b, split,
  { intro ha, by_contra he, exact bad (star_of_branch h ha he) },
  { intro ha, by_contra he, exact bad (star_of_branch h.flip ha he).flip }
end


/-- More than four values, with no finiteness assumption on either type. -/
def large (x : W → U) :=
  ∀ l : list U, l.length ≤ 4 → ∃ w, x w ∉ l

theorem diagonal (h : passes x y) (m : matching x y) (hx : large x)
  (hy : large y) (a : W) : x a = y a :=
begin
  by_contra off,
  cases hx [x a,y a] (nat.le_trans (nat.le_succ 2) (nat.le_succ 3)) with b hb,
  have ba : x b ≠ x a := λ p,hb (or.inl p),
  have by' : x b ≠ y a := λ p,hb (or.inr (or.inl p)),
  cases hy [x a,x b,y a,y b] (nat.le_refl _) with c hc,
  have cx : y c ≠ x a := λ e,hc (or.inl e),
  have cz : y c ≠ x b := λ e,hc (or.inr (or.inl e)),
  have ca : y c ≠ y a := λ e,hc (or.inr (or.inr (or.inl e))),
  have cb : y c ≠ y b := λ e,hc (or.inr (or.inr (or.inr (or.inl e)))),
  cases hy [y a,y b,y c] (nat.le_succ 3) with d hd,
  have da : y d ≠ y a := λ e,hd (or.inl e),
  have db : y d ≠ y b := λ e,hd (or.inr (or.inl e)),
  have dc : y d ≠ y c := λ e,hd (or.inr (or.inr (or.inl e))),
  refine h (λ u,u = x a ∨ u = x b) (λ u,u = y a ∨ u = y c) _
    a b c d (or.inl rfl) (or.inl rfl) (or.inr rfl) _ _ (or.inr rfl) _ _,
  { intros u hu, cases hu with hu hu; subst u,
    { intro q,exact or.elim q off (ne.symm cx) },
    { intro q,exact or.elim q by' (ne.symm cz) } },
  { intro q,exact or.elim q (λ e,ba ((m b a).mpr e)) (ne.symm cb) },
  { intro q,exact or.elim q (λ e,ca ((m c a).mp e)) (λ e,cb ((m c b).mp e)) },
  { intro q,exact or.elim q (λ e,da ((m d a).mp e)) (λ e,db ((m d b).mp e)) },
  { intro q,exact or.elim q da dc }
end

end marks
end ds
