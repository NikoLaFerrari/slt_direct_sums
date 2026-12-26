/-
For a family of distinct words with double-star pair projections, encode
one base word by zero. For any other word choose a smallest fiber containing
it but excluding the base. Two distinct words cannot choose the same fiber.
-/
import .Cuts
noncomputable theory
namespace ds
namespace marks
local attribute [instance] classical.prop_decidable
variables {A W J V : Type} {n : ℕ}

def encodes (g : W → A) (p : V → Prop) :=
  ∃ f : W → V, (∀ u,p (f u)) ∧ ∀ u v,f u = f v → g u = g v

lemma recode {g : W → A} {p : V → Prop} {z : V}
  (h : encodes g p) (hz : p z) (o : W) :
  ∃ f : W → V, (∀ u,p (f u)) ∧ (∀ u,g u ≠ g o → f u ≠ z) ∧
                         ∀ u v,f u = f v → g u = g v :=
begin
  cases h with f hf,
  let s := λ v : V,if v = z then f o else if v = f o then z else v,
  have sz : s z = f o := if_pos rfl,
  have so : s (f o) = z,
  { dsimp only [s], by_cases b : f o = z,
    { rw [if_pos b,b] }, { rw [if_neg b,if_pos rfl] } },
  have back : ∀ v, s (s v) = v,
  { intro v, by_cases a : v = z,
    { rw [a,sz,so] },
    { by_cases b : v = f o,
      { rw [b,so,sz] },
      { have e : s v = v := (if_neg a).trans (if_neg b), rw [e,e] } } },
  have inj : function.injective s := λ a b e,
    (back a).symm.trans ((congr_arg s e).trans (back b)),
  refine ⟨λ u,s (f u),_,λ u hu e,hu (hf.2 _ _ (inj (e.trans so.symm))),
            λ u v e,hf.2 _ _ (inj e)⟩,
  intro u, change p (s (f u)), dsimp only [s],
  by_cases a : f u = z,
  { rw if_pos a,exact hf.1 _ },
  { rw if_neg a,by_cases b : f u = f o,
    { rw if_pos b,exact hz },
    { rw if_neg b,exact hf.1 _ } }
end

lemma strict_number {p q : W → Prop} {l : list W}
  (h : simple l) {u : W} (hu : u ∈ l)
  (inc : ∀ v, p v → q v) (yes : q u) (no : ¬p u) :
  number l p < number l q :=
begin
  have t : simple (u :: keep p l) := ⟨λ he,no (kept.1 he).2,h.keep p⟩,
  change (u :: keep p l).length ≤ (keep q l).length, apply t.le,
  intros v hv, apply kept.mpr, cases hv with e e,
  { subst v, exact ⟨hu,yes⟩ }, { exact ⟨(kept.1 e).1,inc v (kept.1 e).2⟩ }
end

lemma minimum (r : J → ℕ) (p : J → Prop) :
  ∀ i, p i → ∃ j,p j ∧ ∀ k,p k → r j ≤ r k :=
begin
  have aux : ∀ m : ℕ, ∀ i,p i → r i = m → ∃ j,p j ∧ ∀ k,p k → r j ≤ r k,
  { intro m, induction m using nat.strong_induction_on with m ih,
    intros i hi ei,
    by_cases small : ∃ k,p k ∧ r k < m,
    { cases small with k hk, exact ih _ hk.2 k hk.1 rfl },
    { refine ⟨i,hi,_⟩, intros k pk, rw ei, apply le_of_not_gt,
      intro lt, exact small ⟨k,pk,lt⟩ } },
  exact λ i hi,aux _ i hi rfl
end

variables {g : J → W → A} {l : list W} {o u v : W} {i j : J}

def load (l : list W) (g : J → W → A) (u : W) (i : J) :=
  number l (λ t,g i t = g i u)

def best (l : list W) (g : J → W → A) (o u : W) (i : J) :=
  g i u ≠ g i o ∧ ∀ j,g j u ≠ g j o → load l g u i ≤ load l g u j

lemma bound_fiber (h : star (g i) (g j)) (a : g i u ≠ g i o)
  (e : g i u = g i v) (d : g j u ≠ g j v) (b : g j u ≠ g j o) :
  ∀ t,g j t = g j u → g i t = g i u :=
begin
  cases h with c h, cases h with f h,
  have ic : g i u = g i c,
  { by_contra bad, exact d ((or.resolve_left (h u) bad).trans
      (or.resolve_left (h v) (λ q,bad (e.trans q))).symm) },
  have of' : g j o = g j f :=
    or.resolve_left (h o) (λ q,a (ic.trans q.symm)),
  intros t ht, have m : g i t = g i c :=
    or.resolve_right (h t) (λ q,b (ht.symm.trans (q.trans of'.symm))),
  exact m.trans ic.symm
end

lemma contradiction_at (sl : simple l) (hv : v ∈ l)
  (h : star (g i) (g j)) (a : best l g o u i)
  (e : g i u = g i v) (d : g j u ≠ g j v) : g j u = g j o :=
begin
  by_contra b,
  exact (not_lt_of_ge (a.2 j b)) (strict_number sl hv (bound_fiber h a.1 e d b)
    e.symm (ne.symm d))
end

lemma no_collision (sl : simple l) (all : ∀ t,t ∈ l)
  (sep : ∀ u v,(∀ i,g i u = g i v) → u = v)
  (st : ∀ i j,i ≠ j → star (g i) (g j))
  (a : best l g o u i) (b : best l g o v i) (e : g i u = g i v) :
  u = v :=
begin
  apply sep, intro j, by_contra d,
  have h := st i j (λ q,d (q ▸ e)),
  exact d ((contradiction_at sl (all v) h a e d).trans
     (contradiction_at sl (all u) h b e.symm (ne.symm d)).symm)
end

/-- Each position has its own collection of codewords. Distinct
collections may share just their zero word. -/
theorem pack (sizeW : size W n) (target : list V) (z : V) (hz : z ∈ target)
  (sep : ∀ u v,(∀ i,g i u = g i v) → u = v)
  (st : ∀ i j,i ≠ j → star (g i) (g j))
  (p : J → V → Prop) (sub : ∀ i t,p i t → t ∈ target) (zero : ∀ i,p i z)
  (inter : ∀ i j t,p i t → p j t → t ≠ z → i = j)
  (cap : ∀ i,encodes (g i) (p i)) : n ≤ target.length :=
begin
  cases sizeW with words hw, rw ←hw.2.2, by_cases neW : ¬ nonempty W,
  { cases words with u ws, { exact nat.zero_le _ }, { exact false.elim (neW ⟨u⟩) } },
  let o : W := classical.choice (classical.by_contradiction neW),
  have steps : ∀ i : J, ∃ f : W → V, (∀ u,p i (f u)) ∧ (∀ u,g i u ≠ g i o → f u ≠ z) ∧
                         ∀ u v,f u = f v → g i u = g i v,
  { intro i, exact recode (cap i) (zero i) o },
  cases classical.axiom_of_choice steps with f hf,
  have choices : ∀ u : W, ∃ t : V, (u = o ∧ t = z) ∨ ∃ i,best words g o u i ∧ f i u = t,
  { intro u, by_cases hu : u = o,
    { exact ⟨z,or.inl ⟨hu,rfl⟩⟩ },
    have dif : ∃ i,g i u ≠ g i o,
    { by_contra same, exact hu (sep _ _ (λ i,classical.by_contradiction
        (λ d,same ⟨i,d⟩))) },
    cases dif with i hi, cases minimum (load words g u) (λ j,g j u ≠ g j o) i hi with j hj,
    exact ⟨f j u,or.inr ⟨j,hj,rfl⟩⟩ },
  cases classical.axiom_of_choice choices with c hc,
  apply hw.1.inject (show W → V,from c),
  { intros a ha b hb eq,
    cases hc a with ao ai; cases hc b with bo bj,
    { exact ao.1.trans bo.1.symm },
    { cases bj with j hj, exact false.elim ((hf j).2.1 b hj.1.1
        (hj.2.trans (eq.symm.trans ao.2))) },
    { cases ai with i hi, exact false.elim ((hf i).2.1 a hi.1.1
        (hi.2.trans (eq.trans bo.2))) },
    { cases ai with i hi, cases bj with j hj,
      have e : f i a = f j b := hi.2.trans (eq.trans hj.2.symm),
      have same := inter i j (f i a) ((hf i).1 a) (e.symm ▸ (hf j).1 b)
        ((hf i).2.1 a hi.1.1),
      subst j,exact no_collision hw.1 hw.2.1 sep st hi.1 hj.1 ((hf i).2.2 a b e) } },
  { intros u hu, change c u ∈ target, cases hc u with uo ui,
    { rw uo.2, exact hz },
    { cases ui with i hi, rw ←hi.2, exact sub i _ ((hf i).1 u) } }
end

end marks
end ds
