/-
An independent bit on a factor raises both its own dimension and the
dimension of the whole product by exactly one when all factors have
constant inputs. This gives every integer from the sum to the maximum.
-/
import .Separate
noncomputable theory
namespace ds
variables {J : Type} {s : J} {l : list J} {F : J → family} {m : ℕ} {k t : J → ℕ}

local attribute [instance] classical.prop_decidable

def grow_one (F : J → family) (j : J) : J → family :=
  λ i, if i = j then (F j).adjoin else F i

lemma grow_self (F : J → family) (j : J) : grow_one F j j = (F j).adjoin :=
  if_pos rfl

lemma grow_ne (F : J → family) {i j : J} (e : i ≠ j) : grow_one F j i = F i :=
  if_neg e

def with_anchors (k : J → ℕ) (m : ℕ) :=
  ∃ F : J → family, instance_of F k ∧ (∀ j,anchor (F j)) ∧ (tensor F).dim m

lemma with_anchors.drop (h : with_anchors k m) : attained k m :=
by cases h with F h; exact ⟨F,h.1,h.2.2⟩

lemma with_anchors.step (h : with_anchors k m) (j : J) :
  with_anchors (put k j (k j+1)) (m+1) :=
begin
  cases h with F h, let G := grow_one F j,
  have d := λ i,(h.1 i).2.2, have a := h.2.1,
  refine ⟨G,_,_,_⟩,
  { intro i, dsimp only [G], by_cases eq : i = j,
    { subst i, rw [grow_self,put_self], 
      exact ⟨(F j).adjoin_finite (h.1 j).1,(F j).adjoin_inhabited (h.1 j).2.1,
        (F j).adjoin_dim (h.1 j).2.1.1 (d j)⟩ },
    { rw [grow_ne _ eq,put_ne _ _ eq], exact h.1 i } },
  { intro i, dsimp only [G], by_cases eq : i = j,
    { subst i, rw grow_self, exact (F j).adjoin_anchor (a j) },
    { rw grow_ne _ eq, exact a i } },
  { have r : others G j = others F j := funext (λ x,grow_ne _ x.property),
    have e : G j = (F j).adjoin := grow_self _ _,
    rw [separate_dim G j,divided,e,r],
    exact add_product_dim (a j) (tensor_anchor (λ i : rest j,a i.val))
      ((separate_dim F j _).1 h.2.2) }
end

lemma add_total (h : simple l) {j : J} (mem : j ∈ l) (k : J → ℕ) :
  total l (put k j (k j+1)) = total l k + 1 :=
begin
  induction l with a l ih, { cases mem },
  rw simple at h, rw [total,total], by_cases eq : a = j,
  { subst a, rw put_self, have e : total l (put k j (k j+1)) = total l k :=
      total_eq (λ x hx,put_ne _ _ (λ e,h.1 (e ▸ hx))),
    rw [e,nat.add_right_comm] },
  { rw [put_ne _ _ eq,ih h.2 (or.resolve_left mem (ne.symm eq)),nat.add_assoc] }
end

lemma add_sum (h : covers s l) (k : J → ℕ) (j : J) :
  many_sum (put k j (k j+1)) s l = many_sum k s l + 1 :=
begin
  have t := add_total (show simple (s::l),from ⟨h.2.1,h.1⟩) (h.2.2 j) k,
  rw [many_sum,many_sum,total_add,total_add (s::l) k,t,nat.add_right_comm]
end

lemma raise_to (h : covers s l) (n : ℕ) (j : J)
  (d : with_anchors t (many_sum t s l + m)) :
  with_anchors (put t j (t j+n)) (many_sum (put t j (t j+n)) s l + m) :=
begin
  induction n with n ih,
  { change with_anchors (put t j (t j)) (many_sum (put t j (t j)) s l + m),
    rw system.put_old, exact d },
  { let u := put t j (t j+n), have e : u j = t j+n := put_self _ _ _,
    have same : put u j (u j+1) = put t j (t j+n.succ),
    { funext x, by_cases eq : x = j, { subst x, rw [put_self,e,put_self,nat.add_succ (t j) n] },
      { rw [put_ne _ _ eq,put_ne _ _ eq], exact put_ne _ _ eq } },
    have w := ih.step j,
    rw [←same,add_sum h,nat.add_right_comm], exact w }
end

lemma raise_all (h : covers s l) (d : ∀ j, t j ≤ k j)
  (u : with_anchors t (many_sum t s l + m)) :
  with_anchors k (many_sum k s l + m) :=
begin
  have aux : ∀ v : list J, (∀ j,j ∉ v → t j = k j) →
    with_anchors k (many_sum k s l + m),
  { intro v, induction v with a v ih generalizing t,
    { intro done, have e : t = k := funext (λ j,done j (λ w,w)), subst t, exact u },
    { intro done, cases nat.le.dest (d a) with n hn,
      have step := raise_to h n a u, rw hn at step,
      refine ih _ step _,
      { intro j, by_cases eq : j = a,
        { subst j, rw put_self },
        { rw put_ne _ _ eq, exact d j } },
      { intros j nj, by_cases eq : j = a,
        { subst j, rw put_self },
        { rw put_ne _ _ eq, exact done j (λ e,nj (or.resolve_left e eq)) } } } },
  exact aux (s :: l) (λ j off, false.elim (off (h.2.2 j)))
end
end ds
