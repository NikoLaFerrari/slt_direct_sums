/-
The same binary partition is used on two hidden marks. The direction
of functional determination may depend on the partition.
-/
import .Cuts
noncomputable theory
namespace ds
namespace shared
open marks
local attribute [instance] classical.prop_decidable
variables {U W I : Type} {x y : W → U}

def varies (x : W → U) := ∃ a b, x a ≠ x b
def determines (A : U → Prop) (x y : W → U) :=
  ∀ a b, (A (x a) ↔ A (x b)) → (A (y a) ↔ A (y b))

def tests (x y : W → U) :=
  ∀ A : U → Prop, determines A x y ∨ determines A y x

lemma flip (t : tests x y) : tests y x := λ A,or.swap (t A)

/-- If x varies then it determines all of y, including constant y. -/
lemma factor (t : tests x y) (hx : varies x) :
  ∀ a b, x a = x b → y a = y b :=
begin
  intros a b ab, by_contra dif,
  have cex : ∃ c,x c ≠ x a,
  { cases hx with c hc, cases hc with d ne, by_cases e : x c = x a,
    { exact ⟨d,λ q,ne (e.trans q.symm)⟩ },
    { exact ⟨c,e⟩ } },
  cases cex with c hc,
  cases split_pairs _ _ _ _ dif hc with A h, cases h with ya h,
  cases h with yb cx, cases t A with h h,
  { exact yb ((h a b (by rw ab)).mp ya) },
  { by_cases yc : A (y c),
    { exact cx (h c a ⟨λ _,ya,λ _,yc⟩) },
    { have e := h c b ⟨λ v,false.elim (yc v),λ v,false.elim (yb v)⟩,
      rw ←ab at e, exact cx e } }
end

def three (W : Type) := ∀ a b : W, ∃ c, c ≠ a ∧ c ≠ b

/-- Two distinct rows cannot share a mark across these two columns. -/
lemma cross (t : tests x y) (ix : function.injective x)
  (iy : function.injective y) (many : three W)
  {a b : W} (ne : a ≠ b) : x a ≠ y b :=
begin
  intro eq, cases many a b with c hc,
  let A := λ u,u = x a,
  have xa : A (x a) := rfl,
  have yb : A (y b) := eq.symm,
  have xb : ¬ A (x b) := λ h,ne (ix h).symm,
  have xc : ¬ A (x c) := λ h,hc.1 (ix h),
  have ya : ¬ A (y a) := λ h,ne (iy (h.trans eq)),
  have yc : ¬ A (y c) := λ h,hc.2 (iy (h.trans eq)),
  cases t A with h h,
  { exact yc ((h b c ⟨λ v,false.elim (xb v),λ v,false.elim (xc v)⟩).mp yb) },
  { exact xc ((h a c ⟨λ v,false.elim (ya v),λ v,false.elim (yc v)⟩).mp xa) }
end

lemma agree (t : tests x y) (ix : function.injective x)
  (iy : function.injective y) (many : three W) : x = y :=
begin
  funext a, by_contra off, cases many a a with b hb, cases many a b with c hc,
  let A := λ u,u = x a ∨ u = y b,
  have xa : A (x a) := or.inl rfl,
  have yb : A (y b) := or.inr rfl,
  have ya : ¬ A (y a) := λ h,or.elim h (ne.symm off) (λ e,hb.1 (iy e).symm),
  have xc : ¬ A (x c) := λ h,or.elim h (λ e,hc.1 (ix e)) (cross t ix iy many hc.2),
  have yc : ¬ A (y c) := λ h,or.elim h (cross (flip t) iy ix many hc.1) (λ e,hc.2 (iy e)),
  cases t A with h h,
  { by_cases xb : A (x b),
    { exact ya ((h b a ⟨λ _,xa,λ _,xb⟩).mp yb) },
    { exact yc ((h b c ⟨λ v,false.elim (xb v),λ v,false.elim (xc v)⟩).mp yb) } },
  { exact xc ((h a c ⟨λ v,false.elim (ya v),λ v,false.elim (yc v)⟩).mp xa) }
end
end shared
open shared

/-- Index the possible visible words by W. With at least three, all
varying coordinates read one common hidden mark. Their visible
projection alone still distinguishes every observed word. -/
theorem shared_cuts {U W I L : Type} (x : I → W → U) (lab : I → U → L)
  (test : ∀ i j,i ≠ j → tests (x i) (x j))
  (vis : function.injective (λ w i, lab i (x i w)))
  (hw : nonempty W) (many : three W) :
  ∃ h : W → U, (∀ i, varies (x i) → x i = h) ∧
    function.injective (λ w (i : {j // varies (x j)}), lab i.val (h w)) :=
begin
  have iv : ∀ i, varies (x i) → function.injective (x i),
  { intros i hi a b e, apply vis, apply funext, intro j,
    by_cases ij : i = j,
    { subst j, exact congr_arg (lab i) e },
    { exact congr_arg (lab j) (factor (test i j ij) hi a b e) } },
  have existsi : ∃ i,varies (x i),
  { let w := classical.choice hw, cases many w w with v hv, by_contra none,
    apply hv.1, apply vis, apply funext, intro i,
    have eq : x i v = x i w := classical.by_contradiction (λ bad,none ⟨i,v,w,bad⟩),
    exact congr_arg (lab i) eq },
  cases existsi with i hi,
  have same : ∀ j,varies (x j) → x j = x i,
  { intros j hj, by_cases ji : j = i,
    { rw ji },
    { exact agree (test j i ji) (iv j hj) (iv i hi) many } },
  refine ⟨x i, same, _⟩, intros a b e,
  apply vis, apply funext, intro j, by_cases hj : varies (x j),
  { change lab j (x j a) = lab j (x j b),
    rw same j hj, exact congr_fun e ⟨j,hj⟩ },
  { have eq : x j a = x j b := classical.by_contradiction (λ bad,hj ⟨a,b,bad⟩),
    exact congr_arg (lab j) eq }
end

end ds
