/-
The palette step for total list covers. Types represent the exact cardinalities
in the finite inequality. F, G, X and Y need not themselves be finite.
-/
import .Finite
noncomputable theory
namespace ds
namespace palettes
open function
local attribute [instance] classical.prop_decidable
variables {X Y F G A B I J K V D : Type}

def hard (f : F → X → A) (I K : Type) : Prop :=
∀ c : X → K, ∃ (k : K) (u : F) (x : I → X),
  (∀ i, c (x i) = k) ∧ injective (λ i, f u (x i))

/-- If every K-tuple misses a profile, fill a simple list of indices
with distinct profiles. -/
lemma fill {d : V → D} (v : V)
  (miss : ∀ t : K → V, ∃ w, ∀ k, d w ≠ d (t k))
  (l : list K) (hl : simple l) :
  ∃ t : K → V, ∀ a ∈ l, ∀ b ∈ l, d (t a) = d (t b) → a = b :=
begin
  induction l with k l ih,
  { exact ⟨λ _, v, λ a ha, by cases ha⟩ },
  rw simple at hl,
  cases ih hl.2 with t ht,
  cases miss t with w fresh,
  refine ⟨put t k w,_⟩,
  intros a ha b hb eq,
  cases ha with ha ha,
  { subst a, rw put_self at eq,
    cases hb with hb hb,
    { exact hb.symm },
    { rw put_ne _ _ (λ e : b = k, hl.1 (e ▸ hb)) at eq,
      exact false.elim (fresh b eq) } },
  { rw put_ne _ _ (λ e : a = k, hl.1 (e ▸ ha)) at eq,
    cases hb with hb hb,
    { subst b, rw put_self at eq, exact false.elim (fresh a eq.symm) },
    { rw put_ne _ _ (λ e : b = k, hl.1 (e ▸ hb)) at eq,
      exact ht a ha b hb eq } }
end

/-- Either a K-coloring determines the profile or there are |K|+1
different profiles. -/
lemma pack (h : listed K) (d : V → D) :
  (∃ c : V → K, ∀ v w, c v = c w → d v = d w) ∨
  (∃ t : option K → V, injective (λ k, d (t k))) :=
begin
  by_cases hv : ¬ nonempty V,
  { left, refine ⟨λ v,false.elim (hv ⟨v⟩),_⟩, intro v, exact false.elim (hv ⟨v⟩) },
  by_cases he : ∃ t : K → V, ∀ v, ∃ k, d v = d (t k),
  { left, cases he with t ht,
    let c : V → K := λ v,classical.some (ht v),
    have hc : ∀ v, d v = d (t (c v)) := λ v,classical.some_spec (ht v),
    refine ⟨c,_⟩, intros v w hw, rw [hc v, hc w, hw] },
  right,
  have miss : ∀ t : K → V, ∃ w, ∀ k, d w ≠ d (t k),
  { intro t, apply classical.by_contradiction, intro h',
    apply he, refine ⟨t,_⟩, intro w, apply classical.by_contradiction, intro h'',
    exact h' ⟨w,λ k e,h'' ⟨k,e⟩⟩ },
  cases h.size with n hn, cases hn with l hl,
  cases fill (classical.choice (classical.by_contradiction hv)) miss l hl.1 with t ht,
  cases miss t with w hw,
  refine ⟨λ k,option.cases_on k w t,_⟩,
  intros a b e, cases a with a; cases b with b,
  { refl },
  { exact false.elim (hw b e) },
  { exact false.elim (hw a e.symm) },
  { exact congr_arg some (ht a (hl.2.1 a) b (hl.2.1 b) e) }
end

lemma collision (h : listed K) (r : option K → K) :
  ∃ i j, i ≠ j ∧ r i = r j :=
begin
  cases h.size with n hn,
  apply classical.by_contradiction, intro ne,
  have hi : injective r,
  { intros a b e, exact classical.by_contradiction (λ bad,ne ⟨a,b,bad,e⟩) },
  exact nat.not_succ_le_self n (hn.opt.le hn r hi)
end

def fiber (p : Y → D) (s : D) := {y : Y // p y = s}

lemma hard_part (g : G → Y → B) (p : Y → D) (h : hard g J (D × K)) :
  ∃ s : D, hard (λ (v : G) (y : fiber p s),g v y.val) J K :=
begin
  apply classical.by_contradiction, intro bad,
  have no : ∀ s : D, ∃ d : fiber p s → K,
    ¬ ∃ (k : K) (v : G) (w : J → fiber p s),
       (∀ i, d (w i) = k) ∧ injective (λ i, g v (w i).val),
  { intro s, apply classical.by_contradiction, intro no,
    apply bad, refine ⟨s,_⟩, intro d,
    apply classical.by_contradiction, exact λ nt, no ⟨d,nt⟩ },
  let d := λ s,classical.some (no s),
  let a := λ y : Y, (show fiber p (p y),from ⟨y,rfl⟩),
  cases h (λ y, (p y,d (p y) (a y))) with t ht,
  cases ht with v ht, cases ht with w hw,
  have hp : ∀ j, p (w j) = t.1 := λ j,congr_arg prod.fst (hw.1 j),
  let z : J → fiber p t.1 := λ j,⟨w j,hp j⟩,
  apply classical.some_spec (no t.1), refine ⟨t.2,v,z,_,hw.2⟩,
  have change_fiber : ∀ y s (he : p y = s), d s ⟨y,he⟩ = d (p y) (a y),
  { intros y s he, subst s },
  intro j, exact (change_fiber _ _ (hp j)).trans (congr_arg prod.snd (hw.1 j))
end

def many (g : G → V → B) (J : Type) (v : G) :=
∃ w : option (option J) → V, injective (λ i, g v (w i))

lemma columns (g : G → V → B) (h : listed K)
  (hg : hard g (option (option J)) K) :
  ∃ t : option K → V, ∀ i j, i ≠ j →
    ∃ v, many g J v ∧ g v (t i) ≠ g v (t j) :=
begin
  let d := λ w : V, λ v : {v : G // many g J v},g v.val w,
  cases pack h d with hs hs,
  { cases hs with c hc, cases hg c with k hk,
    cases hk with v hk, cases hk with w hw,
    let u : {v : G // many g J v} := ⟨v,w,hw.2⟩,
    have E := congr_fun (hc (w none) (w (some none))
      ((hw.1 none).trans (hw.1 (some none)).symm)) u,
    have bad : (none : option (option J)) = some none := hw.2 E,
    cases bad },
  { cases hs with t ht, refine ⟨t,_⟩, intros i j ne,
    apply classical.by_contradiction, intro bad, apply ne, apply ht,
    apply funext, intro v,
    apply classical.by_contradiction, exact λ e, bad ⟨v.val,v.property,e⟩ }
end

/-- Drop an index so that all remaining values avoid a named value,
even if the named value was originally absent. -/
lemma avoid (f : V → B) {w : option J → V}
  (hw : injective (λ i,f (w i))) (b : B) :
  ∃ z : J → V, injective (λ i, f (z i)) ∧ ∀ i, f (z i) ≠ b :=
begin
  by_cases h : ∃ j : J, f (w (some j)) = b,
  { cases h with j hj,
    let a := λ i : J, swap_root j (some i),
    refine ⟨λ i,w (a i),_,_⟩,
    { intros i k e, have eq := congr_arg (swap_root j) (hw e),
      change swap_root j (swap_root j (some i)) = swap_root j (swap_root j (some k)) at eq,
      rw [swap_twice,swap_twice] at eq, exact option.some.inj eq },
    { intros i e, have eq := congr_arg (swap_root j) (hw (e.trans hj.symm)),
      change swap_root j (swap_root j (some i)) = swap_root j (some j) at eq,
      rw [swap_twice] at eq, simp [swap_root] at eq, exact eq } },
  { refine ⟨λ i, w (some i),_,_⟩,
    { intros i k e, exact option.some.inj (hw e) },
    { exact λ i e,h ⟨i,e⟩ } }
end


def glue (x : I → X) (z : J → X) : I ⊕ J → X
| (sum.inl i) := x i
| (sum.inr j) := z j

/-- Disjoint color witnesses can be added. -/
lemma combine (c : X → K) (f : X → A) (k : K)
  (x : I → X) (z : J → X)
  (hx : ∀ i,c (x i) = k) (hz : ∀ j,c (z j) = k)
  (ix : injective (λ i,f (x i))) (iz : injective (λ j,f (z j)))
  (sep : ∀ i j,f (x i) ≠ f (z j)) :
  (∀ a, c (glue x z a) = k) ∧ injective (λ a,f (glue x z a)) :=
begin
  split,
  { intro a, cases a with i j, exact hx i, exact hz j },
  { intros a b e, cases a with i j; cases b with i' j',
    { exact congr_arg sum.inl (ix e) },
    { exact false.elim (sep i j' e) },
    { exact false.elim (sep i' j e.symm) },
    { exact congr_arg sum.inr (iz e) } }
end

def palette (c : X × Y → K) (y : Y) (k : K) := ∃ x, c (x,y) = k

end palettes
open palettes

/-- Palette step for the lower bound. If K, I and J have sizes p, A and
b-2, the color budgets are p^(p+1), (2^p)*p and p respectively. The
guaranteed size in the conclusion is 2*A+b-2. -/
theorem palette_step {X Y F G A B I J K : Type} [inhabited I]
  {f : F → X → A} {g : G → Y → B} (h : listed K)
  (hf : hard f I (option K → K))
  (hg : hard g (option (option J)) ((K → Prop) × K)) :
  hard (λ (u : F × G) (z : X × Y), (f u.1 z.1,g u.2 z.2)) ((I ⊕ I) ⊕ J) K :=
begin
  intro c,
  cases hard_part g (palette c) hg with s hs,
  let V := fiber (palette c) s,
  let g' := λ (v : G) (y : V),g v y.val,
  cases columns g' h hs with t ht,
  cases hf (λ x i,c (x,(t i).val)) with r hr, cases hr with u hu,
  cases hu with x hx,
  cases collision h r with i hi, cases hi with j hij,
  cases ht i j hij.1 with v hv, cases hv.1 with w hw,
  cases avoid (g' v) hw (g' v (t i)) with z hz,
  cases @avoid B J (option J) (λ d,g' v (z d)) id hz.1 (g' v (t j)) with l' hl,
  let l := λ d : J,z (l' d),
  let q := λ a : X × Y,(f u a.1,g v a.2),
  let k := r i,
  let a := λ i' (b : I),(x b,(t i').val),
  have ca : ∀ b, c (a i b) = k := λ b,congr_fun (hx.1 b) i,
  have cb : ∀ b, c (a j b) = k := λ b,(congr_fun (hx.1 b) j).trans hij.2.symm,
  have ia : ∀ d, function.injective (λ b,q (a d b)) :=
    by intros d b b' e; have e' := congr_arg prod.fst e; exact hx.2 e',
  have sep : ∀ b b', q (a i b) ≠ q (a j b') := by intros b b' e; have e' := congr_arg prod.snd e; exact hv.2 e',
  have h2 := combine c q k (a i) (a j) ca cb (ia i) (ia j) sep,
  have present : ∀ y : V, palette c y.val k,
  { intro y, rw [y.property,←(t i).property],
    exact ⟨x (default : I),ca (default : I)⟩ },
  let add := λ d : J,(classical.some (present (l d)),(l d).val),
  have more : ∀ d,c (add d) = k := λ d,classical.some_spec (present (l d)),
  have distinct : function.injective (λ d, q (add d)) :=
    by intros d d' e; have e' := congr_arg prod.snd e; exact hl.1 e',
  refine ⟨k,(u,v),glue (glue (a i) (a j)) add,_⟩,
  apply combine c q k _ _ h2.1 more h2.2 distinct,
  intros b d e, cases b with b b,
  { -- Both exclusions must survive the second deletion.
    have e' := congr_arg prod.snd e.symm, exact hz.2 (l' d) e' },
  { have e' := congr_arg prod.snd e.symm, exact hl.2 d e' }
end

end ds
