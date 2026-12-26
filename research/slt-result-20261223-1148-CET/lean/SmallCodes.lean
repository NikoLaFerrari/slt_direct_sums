/-
Two elementary coding lemmas. A list of symbols can be put in bijection
with a sublist of any sufficiently long list without repetitions. When
two binary tests omit a corner, three codewords suffice.
-/
import .FiberCodes
noncomputable theory
namespace ds
namespace marks
local attribute [instance] classical.prop_decidable
variables {A W B V : Type} {x : W → A} {g : W → B} {p : V → Prop}

lemma assign (dep : ∀ a b,x a = x b → g a = g b) (z : V) :
  ∀ (l : list A) (t : list V),simple t → l.length ≤ t.length →
  (∀ v ∈ t,p v) → ∃ f : W → V, (∀ a,x a ∈ l → f a ∈ t) ∧
                   ∀ a b,x a ∈ l → x b ∈ l → f a = f b → g a = g b :=
begin
  intro l, induction l with a l ih,
  { intros t ht len good, exact ⟨λ _,z,λ u hu,false.elim hu,λ u v hu,false.elim hu⟩ },
  intros t ht len good, cases t with v t,
  { exact false.elim (nat.not_lt_zero _ len) },
  rw simple at ht,
  cases ih t ht.2 (nat.le_of_succ_le_succ len) (λ w hw,good w (or.inr hw)) with f hf,
  have away : ∀ w,x w ∈ l → f w ≠ v :=
    λ w hw e,ht.1 (e ▸ (hf.1 w hw)),
  refine ⟨λ w,if x w = a then v else f w,_,_⟩,
  { intros w hw, by_cases eq : x w = a,
    { rw if_pos eq, exact or.inl rfl },
    { rw if_neg eq, exact or.inr (hf.1 w (or.resolve_left hw eq)) } },
  { intros u w hu hw e, by_cases eu : x u = a,
    { rw if_pos eu at e, by_cases ew : x w = a,
      { exact dep u w (eu.trans ew.symm) },
      { rw if_neg ew at e, exact false.elim (away w (or.resolve_left hw ew) e.symm) } },
    { rw if_neg eu at e, by_cases ew : x w = a,
      { rw if_pos ew at e, exact false.elim (away u (or.resolve_left hu eu) e) },
      { rw if_neg ew at e, exact hf.2 u w (or.resolve_left hu eu) (or.resolve_left hw ew) e } } }
end

lemma use_four {z a b c : V} (hz : p z) (ha : p a) (hb : p b) (hc : p c)
  (d : simple [z,a,b,c]) (dep : ∀ i j,x i = x j → g i = g j)
  (few : ¬large x) : encodes g p :=
begin
  have small : ∃ l : list A,l.length ≤ 4 ∧ ∀ w,x w ∈ l,
  { by_contra no, apply few, intros l hl, by_contra no',
    exact no ⟨l,hl,λ w,classical.by_contradiction (λ bad,no' ⟨w,bad⟩)⟩ },
  cases small with l hl,
  have ok : ∀ v ∈ [z,a,b,c],p v,
  { intros v hv, cases hv with e hv,
    { subst v,exact hz },cases hv with e hv,
    { subst v,exact ha },cases hv with e hv,
    { subst v,exact hb },cases hv with e hv,
    { subst v,exact hc }, { exact false.elim hv } },
  cases assign dep z l _ d hl.1 ok with f hf,
  exact ⟨f,λ w,ok _ (hf.1 w (hl.2 w)),λ u v,hf.2 u v (hl.2 u) (hl.2 v)⟩
end

lemma three_branches {z a b : V} (hz : p z) (ha : p a) (hb : p b)
  (za : z ≠ a) (zb : z ≠ b) (ab : a ≠ b)
  {L R : W → Prop} (same_on : ∀ u v,L u → L v → g u = g v)
  (same_off : ∀ u v,¬L u → ¬L v → (R u ↔ R v) → g u = g v) :
  encodes g p :=
begin
  let s := λ u : W,if R u then a else b,
  have val : ∀ u,p (s u) ∧ z ≠ s u,
  { intro u,dsimp only [s], by_cases r : R u,
    { rw if_pos r,exact ⟨ha,za⟩ }, { rw if_neg r,exact ⟨hb,zb⟩ } },
  have same : ∀ u v,s u = s v → (R u ↔ R v),
  { intros u v h, dsimp only [s] at h, split,
    { intro hu,by_contra hv, rw [if_pos hu,if_neg hv] at h, exact ab h },
    { intro hv,by_contra hu, rw [if_neg hu,if_pos hv] at h, exact ab h.symm } },
  refine ⟨λ w,if L w then z else s w,_,_⟩,
  { intro w,by_cases he : L w,
    { rw if_pos he,exact hz }, { rw if_neg he,exact (val w).1 } },
  { intros u v e,by_cases hu : L u,
    { rw if_pos hu at e, by_cases hv : L v,
      { exact same_on u v hu hv },
      { rw if_neg hv at e,exact false.elim ((val v).2 e) } },
    { rw if_neg hu at e, by_cases hv : L v,
      { rw if_pos hv at e,exact false.elim ((val u).2 e.symm) },
      { rw if_neg hv at e,exact same_off u v hu hv (same u v e) } } }
end

lemma use_three {z a b : V} (hz : p z) (ha : p a) (hb : p b)
  (za : z ≠ a) (zb : z ≠ b) (ab : a ≠ b)
  {L R : W → Prop}
  (dep : ∀ u v,(L u ↔ L v) → (R u ↔ R v) → g u = g v)
  (no : ∀ u v s t,L u → R u → L v → ¬R v → ¬L s → R s → ¬L t → ¬R t → false) :
  encodes g p :=
begin
  by_cases split : ∃ u v,L u ∧ R u ∧ L v ∧ ¬R v,
  { cases split with u hu, cases hu with v h,
    apply @three_branches W B V g p z a b hz ha hb za zb ab (λ w,¬L w) R,
    { intros s t ls lt, apply dep _ _ ⟨λ y,false.elim (ls y),λ y,false.elim (lt y)⟩,
      split,
      { intro rs,by_contra rt,exact no u v s t h.1 h.2.1 h.2.2.1 h.2.2.2 ls rs lt rt },
      { intro rt,by_contra rs,exact no u v t s h.1 h.2.1 h.2.2.1 h.2.2.2 lt rt ls rs } },
    { intros s t ls lt, exact dep _ _ ⟨λ _,classical.by_contradiction lt,
        λ _,classical.by_contradiction ls⟩ } },
  { apply @three_branches W B V g p z a b hz ha hb za zb ab L R,
    { intros s t ls lt, apply dep _ _ ⟨λ _,lt,λ _,ls⟩,split,
      { intro rs, by_contra rt,exact split ⟨s,t,ls,rs,lt,rt⟩ },
      { intro rt, by_contra rs,exact split ⟨t,s,lt,rt,ls,rs⟩ } },
    { intros s t ls lt, exact dep _ _ ⟨λ y,false.elim (ls y),λ y,false.elim (lt y)⟩ } }
end

end marks
end ds
