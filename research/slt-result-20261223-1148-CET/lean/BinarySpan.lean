/-
Elementary vector spaces over the two-element field. We need only one
exchange lemma. A list of generators can trade one generator for a
vector outside the span of a prescribed sublist.
-/
import .Dimension
noncomputable theory
namespace ds
namespace binary
variables {R : Type}

abbreviation vec (R : Type) := R → bool
def add (f g : vec R) : vec R := λ x, bxor (f x) (g x)
def zero : vec R := λ _,ff
def one : vec R := λ _,tt

lemma cancel (a b : vec R) : add (add a b) a = b :=
  by funext x; unfold add; cases a x; cases b x; refl
lemma self (a : vec R) : add a a = zero :=
  by funext x; unfold add zero; cases a x; refl
lemma single_l (a b c : vec R) : add (add a c) b = add (add a b) c :=
  by funext x; unfold add; cases a x; cases b x; cases c x; refl
lemma single_r (a b c : vec R) : add a (add b c) = add (add a b) c :=
  by funext x; unfold add; cases a x; cases b x; cases c x; refl
lemma double (a b c : vec R) : add (add a c) (add b c) = add a b :=
  by funext x; unfold add; cases a x; cases b x; cases c x; refl

inductive lin (l : list (vec R)) : vec R → Prop
| nil : lin zero
| gen : ∀ {v}, v ∈ l → lin v
| plus : ∀ {a b}, lin a → lin b → lin (add a b)

namespace lin
variables {s t l : list (vec R)} {a u v : vec R}

lemma transfer (h : lin s a) (sub : ∀ f ∈ s, lin t f) : lin t a :=
begin
  induction h with f hf f g hf hg ih ik,
  { exact nil },
  { exact sub _ hf },
  { exact plus ih ik }
end

lemma weaken (h : lin s a) (sub : ∀ f ∈ s, f ∈ t) : lin t a :=
  h.transfer (λ f hf,gen (sub _ hf))

lemma head (h : lin s a) (x : vec R) : lin (x :: s) a :=
  h.weaken (λ f hf,or.inr hf)

lemma tail (h : lin s a) (l : list (vec R)) : lin (l ++ s) a :=
  h.weaken (λ f hf,list.mem_append.2 (or.inr hf))

lemma right (h : lin s a) (l : list (vec R)) : lin (s ++ l) a :=
  h.weaken (λ f hf,list.mem_append.2 (or.inl hf))

lemma drop (h : lin (a :: s) v) : lin s v ∨ lin s (add v a) :=
begin
  induction h with f hf f g hf hg ih ik,
  { exact or.inl nil },
  { cases hf with he he,
    { subst f, rw self, exact or.inr nil },
    { exact or.inl (gen he) } },
  { cases ih with ih ih; cases ik with ik ik,
    { exact or.inl (plus ih ik) },
    { exact or.inr ((single_r f g a) ▸ plus ih ik) },
    { exact or.inr ((single_l f g a) ▸ plus ih ik) },
    { exact or.inl ((double f g a) ▸ plus ih ik) } }
end

lemma exchange (h : lin (l ++ s) a) (escape : ¬lin s a) :
  ∃ t : list (vec R), t.length.succ = l.length ∧
     ∀ v, lin (l ++ s) v → lin (t ++ (a :: s)) v :=
begin
  induction l with x l ih,
  { exact false.elim (escape h) },
  { rw list.cons_append at h,
    by_cases small : lin (l ++ s) a,
    { cases ih small with t ht,
      refine ⟨x :: t,congr_arg nat.succ ht.1,_⟩,
      intros v hv, rw list.cons_append, rw list.cons_append at hv, apply hv.transfer,
      intros f hf, cases hf with he he,
      { exact gen (or.inl he) },
      { exact (ht.2 _ (gen he)).head x } },
    { have all : ∀ f ∈ l ++ s, f ∈ l ++ a :: s,
      { intros f hf, rw list.mem_append at hf ⊢,
        cases hf with h h, { exact or.inl h }, { exact or.inr (or.inr h) } },
      have ax := or.resolve_left h.drop small,
      have xx : lin (l ++ a :: s) x,
      { have ha : lin (l ++ a :: s) a := gen (list.mem_append.2 (or.inr (or.inl rfl))),
        exact (cancel a x) ▸ plus (ax.weaken all) ha },
      refine ⟨l,rfl,_⟩, intros v hv, apply hv.transfer,
      intros f hf, rw list.cons_append at hf, cases hf with he he,
      { subst f, exact xx }, { exact gen (all f he) } } }
end

end lin
end binary
end ds
namespace ds
namespace binary
variables {R : Type}

def spans (s : list (vec R)) := ∀ f, lin s f

/-- Fill the remaining slots with admissible vectors, preserving the
    prescribed list as a prefix of the result. -/
lemma complete (p : vec R → Prop) 
  (rich : ∀ s : list (vec R), (∀ f, p f → lin s f) → spans s)
  (l s : list (vec R)) (h : spans (l ++ s)) :
  ∃ t : list (vec R), t.length ≤ l.length ∧ (∀ f ∈ t, p f) ∧ spans (s ++ t) :=
begin
  have aux : ∀ n : ℕ, ∀ l s : list (vec R), l.length = n → spans (l ++ s) →
    ∃ t : list (vec R), t.length ≤ n ∧ (∀ f ∈ t, p f) ∧ spans (s ++ t),
  { intro n, induction n with n ih,
    { intros l s he hl, cases l with a l,
      { exact ⟨[],nat.le_refl _,λ f hf,false.elim hf,by rw list.append_nil; exact hl⟩ },
      { cases he } },
    { intros l s he hl, by_cases esc : ∃ f, p f ∧ ¬ lin s f,
      { cases esc with a ha, cases (hl a).exchange ha.2 with m hm,
        cases ih m (a :: s) (nat.succ.inj (hm.1.trans he)) (λ f,hm.2 f (hl f)) with t ht,
        refine ⟨a :: t,nat.succ_le_succ ht.1,_,_⟩,
        { intros f hf, cases hf with hf hf,
          { subst f, exact ha.1 }, { exact ht.2.1 f hf } },
        { intro f, apply (ht.2.2 f).weaken,
          intros u hu, rw [list.cons_append,list.mem_cons_iff,list.mem_append] at hu,
          rw [list.mem_append,list.mem_cons_iff],
          cases hu with he hm,
          { exact or.inr (or.inl he) },
          { cases hm with hm hm,
            { exact or.inl hm }, { exact or.inr (or.inr hm) } } } },
      { refine ⟨[],nat.zero_le _,λ f hf,false.elim hf,_⟩, rw list.append_nil,
        apply rich, intros f hf, by_contra nf, exact esc ⟨f,hf,nf⟩ } } },
  exact aux _ l s rfl h
end

lemma lin.vanish {s : list (vec R)} {f : vec R} (h : lin s f)
  {x : R} (z : ∀ v : vec R, v ∈ s → v x = ff) : f x = ff :=
begin
  induction h with v hv u v hu hv iu iv,
  { refl }, { exact z _ hv }, { unfold add, rw [iu,iv], refl }
end

local attribute [instance] classical.prop_decidable
def dot (x : R) : vec R := λ y, if y = x then tt else ff
@[simp] lemma dot_here (x : R) : dot x x = tt := by simp [dot]
lemma dot_off {x y : R} (h : y ≠ x) : dot x y = ff := if_neg h

lemma enough (xs : list R) (q : simple xs)
  (l s : list (vec R)) (h : spans (l ++ s)) (off : ∀ x ∈ xs, ∀ f : vec R, f ∈ s → f x = ff) :
  xs.length ≤ l.length :=
begin
  induction xs with x xs ih generalizing l s,
  { exact nat.zero_le _ },
  { rw simple at q,
    have esc : ¬ lin s (dot x),
    { intro m, have f := m.vanish (off x (or.inl rfl)), rw dot_here at f, cases f },
    cases (h (dot x)).exchange esc with t ht,
    rw ←ht.1, apply nat.succ_le_succ,
    apply ih q.2 t (dot x :: s) (λ v,ht.2 v (h v)),
    intros y hy f hf, cases hf with hf hf,
    { subst f, exact dot_off (λ he,q.1 (he ▸ hy)) },
    { exact off y (or.inr hy) _ hf } }
end

lemma span_length {l : list (vec R)} (h : spans l) {xs : list R} (q : simple xs) :
  xs.length ≤ l.length :=
  enough xs q l [] (by rw list.append_nil; exact h) (λ x hx f hf,false.elim hf)

end binary
end ds
namespace ds
namespace binary
variables {R A : Type}

/-- Characteristic function of one fiber. -/
def cell (k : R → A) (x : R) : vec R := λ y, dot (k x) (k y)
def depends (k : R → A) (v : vec R) := ∀ x y, k x = k y → v x = v y

lemma cell_fixed (k : R → A) (x : R) : depends k (cell k x) :=
  by intros a b e; unfold cell; rw e
lemma cell_here (k : R → A) (x : R) : cell k x x = tt := dot_here _
lemma cell_off {k : R → A} {x y : R} (ne : k y ≠ k x) : cell k x y = ff := dot_off ne
lemma cell_eq {k : R → A} {x y : R} (e : k x = k y) :
  cell k x = cell k y := by unfold cell; rw e

lemma by_cells {s : list (vec R)} {k : R → A} (h : listed R)
  (f : vec R) (con : depends k f) (local_ok : ∀ x, f x = tt → lin s (cell k x)) :
  lin s f :=
begin
  cases h with l cover,
  have aux : ∀ t : list R, ∀ g : vec R, depends k g →
    (∀ x, g x = tt → lin s (cell k x)) → (∀ x, g x = tt → x ∈ t) → lin s g,
  { intro t, induction t with a t ih,
    { intros g hg hgen sub, have eq : g = zero,
      { funext x, cases e : g x, { refl }, { cases sub x e } },
      rw eq, exact lin.nil },
    { intros g hg hgen sub, cases ha : g a,
      { apply ih g hg hgen, intros x hx, cases sub x hx with he ht,
        { subst x, rw ha at hx, cases hx }, { exact ht } },
      { let v := add g (cell k a),
        have lose : ∀ x, v x = tt → g x = tt ∧ x ≠ a,
        { intros x hx, change bxor (g x) (cell k a x) = tt at hx,
          by_cases he : k x = k a,
          { rw [hg x a he,ha,cell_fixed k a x a he,cell_here] at hx, cases hx },
          { rw cell_off he at hx, refine ⟨_,λ e,he (congr_arg k e)⟩,
            cases e : g x, { rw e at hx, cases hx }, { refl } } },
        have hv : lin s v,
        { apply ih v,
          { intros x y he, change bxor (g x) _ = bxor (g y) _, rw [hg x y he,cell_fixed k a x y he] },
          { exact λ x hx,hgen _ (lose x hx).1 },
          { exact λ x hx,or.resolve_left (sub _ (lose x hx).1) (lose x hx).2 } },
        have eq : add v (cell k a) = g,
        { funext x, change bxor (bxor (g x) (cell k a x)) (cell k a x) = g x,
          cases g x; cases cell k a x; refl },
        exact eq ▸ lin.plus hv (hgen a ha) } } },
  exact aux l f con local_ok (λ x hx, cover x)
end

lemma dot_spans {l : list R} (h : ∀ x, x ∈ l) : spans (l.map dot) :=
begin
  intro f, apply @by_cells R R _ id ⟨l,h⟩ f,
  { exact λ x y eq,congr_arg f eq },
  { exact λ x hx,lin.gen (memmap dot (h x)) }
end

end binary
end ds
