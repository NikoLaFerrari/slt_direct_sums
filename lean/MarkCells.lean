/-
Group capacity. The alphabet for each position may be an arbitrary
subset of the natural numbers with default letter zero. Only closure
under resetting any set of positions to zero will be used.
-/
import .SmallCodes
noncomputable theory
namespace ds
namespace marks
local attribute [instance] classical.prop_decidable
variables {W U I : Type}

def blank (I : Type) : I → ℕ := λ _,0
def mask (P : I → Prop) (v : I → ℕ) (j : I) := if P j then v j else 0
def axis (i : I) (a : ℕ) (j : I) := if j = i then a else 0
def available (D : list (I → ℕ)) (P : I → Prop) (v : I → ℕ) :=
  v ∈ D ∧ ∀ j,¬P j → v j = 0
def holds (D : list (I → ℕ)) (y : U → I → ℕ) :=
  ∀ (P : I → Prop) (u : U),mask P (y u) ∈ D

def letters (x : I → W → U) (y : U → I → ℕ) (w : W) (i : I) := y (x i w) i
def visible (x : I → W → U) (y : U → I → ℕ) (P : I → Prop) (w : W) :=
  mask P (letters x y w)
def tested (x : I → W → U) := ∀ i j,i ≠ j → passes (x i) (x j)

variables {D : list (I → ℕ)} {P : I → Prop} {x : I → W → U} {y : U → I → ℕ}
variables {i j : I} {w : W} {a b : ℕ}

lemma axis_at (i : I) (a : ℕ) : axis i a i = a := if_pos rfl
lemma axis_else (h : i ≠ j) (a : ℕ) : axis j a i = 0 := if_neg h
lemma mask_at (h : P i) (v : I → ℕ) : mask P v i = v i := if_pos h
lemma mask_else (h : ¬P i) (v : I → ℕ) : mask P v i = 0 := if_neg h

lemma axis_nonzero (i : I) (ha : a ≠ 0) : blank I ≠ axis i a :=
  λ e,ha ((axis_at i a).symm.trans (congr_fun e.symm i))

lemma axes_differ (ij : i ≠ j) (ha : a ≠ 0) (b : ℕ) : axis i a ≠ axis j b :=
  λ e,ha ((axis_at i a).symm.trans ((congr_fun e i).trans (axis_else ij b)))

lemma holds.masked (h : holds D y) (P : I → Prop) (u : U) :
  available D P (mask P (y u)) :=
  ⟨h P u,λ i hi,mask_else hi _⟩

lemma holds.axis_in (h : holds D y) (hi : P i) (u : U) :
  available D P (axis i (y u i)) :=
begin
  have eq : axis i (y u i) = mask (λ j,j = i) (y u),
  { funext j, by_cases e : j = i,
    { subst j,exact (axis_at _ _).trans (mask_at rfl _).symm },
    { exact (axis_else e _).trans (mask_else e _).symm } },
  refine ⟨eq.symm ▸ h _ u,_⟩,intros j hj,
  exact axis_else (λ e,hj (e.symm ▸ hi)) _
end

lemma visible_at (hi : P i) (x : I → W → U) (y : U → I → ℕ) (u : W) :
  visible x y P u i = y (x i u) i := mask_at hi _

lemma inside (hi : visible x y P w i ≠ 0) : P i :=
  classical.by_contradiction (λ bad,hi (mask_else bad _))

lemma visible_axis (h : holds D y) (hi : visible x y P w i ≠ 0) :
  available D P (axis i (visible x y P w i)) :=
begin
  have e := inside hi, rw visible_at e,exact h.axis_in e _
end

lemma two_axes (h : holds D y) (z : blank I ∈ D)
  (bad : ¬ available D P (visible x y P w)) :
  ∃ i j : I,i ≠ j ∧ visible x y P w i ≠ 0 ∧ visible x y P w j ≠ 0 :=
begin
  have one : ∃ i,visible x y P w i ≠ 0,
  { by_contra no,
    have e : visible x y P w = blank I :=
      funext (λ i,classical.by_contradiction (λ hi,no ⟨i,hi⟩)),
    apply bad, rw e, exact ⟨z,λ i hi,rfl⟩ },
  cases one with i hi, by_contra no, apply bad,
  have eq : visible x y P w = axis i (visible x y P w i),
  { funext j, by_cases ij : i = j,
    { subst j,exact (axis_at _ _).symm },
    { exact (show visible x y P w j = 0,
        from classical.by_contradiction (λ hj,no ⟨i,j,ij,hi,hj⟩)).trans
        (axis_else (ne.symm ij) _).symm } },
  exact eq.symm ▸ visible_axis h hi
end

def narrow (D : list (I → ℕ)) (P : I → Prop) (i j : I) (a b : ℕ) :=
  ∀ v,available D P v → v = blank I ∨ v = axis i a ∨ v = axis j b

lemma narrow.only {k : I}
  (h : narrow D P i j a b) {v : I → ℕ} (ok : available D P v) (nz : v k ≠ 0) :
  (k = i ∧ v k = a) ∨ (k = j ∧ v k = b) :=
begin
  cases h v ok with e e,
  { exact false.elim (nz (congr_fun e k)) },
  cases e with e e,
  { have ki : k = i := classical.by_contradiction
      (λ ne,nz ((congr_fun e k).trans (axis_else ne a))),
    subst k,exact or.inl ⟨rfl,(congr_fun e _).trans (axis_at _ _)⟩ },
  { have kj : k = j := classical.by_contradiction
      (λ ne,nz ((congr_fun e k).trans (axis_else ne b))),
    subst k,exact or.inr ⟨rfl,(congr_fun e _).trans (axis_at _ _)⟩ }
end

lemma narrow.disjoint (h : narrow D P i j a b) (ij : i ≠ j) (hi : P i) (hj : P j)
  (d : holds D y) (m : U) (li : y m i ≠ 0) (lj : y m j ≠ 0) : false :=
begin
  cases h _ (d.masked P m) with eq eq,
  { exact li ((mask_at hi _).symm.trans (congr_fun eq i)) },
  cases eq with eq eq,
  { exact lj ((mask_at hj _).symm.trans ((congr_fun eq j).trans (axis_else (ne.symm ij) a))) },
  { exact li ((mask_at hi _).symm.trans ((congr_fun eq i).trans (axis_else ij b))) }
end

lemma narrow.equal_at (h : narrow D P i j a b) (ij : i ≠ j) (d : holds D y)
  {u v : W} {k : I} (hu : visible x y P u k ≠ 0) (hv : visible x y P v k ≠ 0) :
  visible x y P u k = visible x y P v k :=
begin
  have t := h.only (d.masked P (x k u)) (show mask P (y (x k u)) k ≠ 0,
    from λ e,hu ((visible_at (inside hu) _ _ _).trans ((mask_at (inside hu) _).symm.trans e))),
  have s := h.only (d.masked P (x k v)) (show mask P (y (x k v)) k ≠ 0,
    from λ e,hv ((visible_at (inside hv) _ _ _).trans ((mask_at (inside hv) _).symm.trans e))),
  rw [mask_at (inside hu)] at t, rw [mask_at (inside hv)] at s,
  rw [visible_at (inside hu),visible_at (inside hv)],
  cases t with t t;cases s with s s,
  { exact t.2.trans s.2.symm },
  { exact false.elim (ij (t.1.symm.trans s.1)) },
  { exact false.elim (ij (s.1.symm.trans t.1)) },
  { exact t.2.trans s.2.symm }
end

lemma narrow.side {k : I} (h : narrow D P i j a b) (d : holds D y)
  (nz : visible x y P w k ≠ 0) : k = i ∨ k = j :=
begin
  have t := h.only (visible_axis d nz) (show axis k (visible x y P w k) k ≠ 0,
    from λ e,nz ((axis_at _ _).symm.trans e)),
  exact or.imp and.left and.left t
end

lemma narrow.capacity (h : narrow D P i j a b) (d : holds D y) (z : blank I ∈ D)
  (test : tested x) (ij : i ≠ j) (hi : P i) (hj : P j)
  (ha : available D P (axis i a)) (hb : available D P (axis j b))
  (na : a ≠ 0) (nb : b ≠ 0) :
  encodes (visible x y P) (available D P) :=
begin
  have no := test i j ij (λ t,y t i ≠ 0) (λ t,y t j ≠ 0) (h.disjoint ij hi hj d),
  refine use_three (show available D P (blank I),from ⟨z,λ _ _,rfl⟩)
    ha hb (axis_nonzero i na) (axis_nonzero j nb) (axes_differ ij na b) _ no,
  intros u v el er, funext k,
  have nz : (visible x y P u k ≠ 0 ↔ visible x y P v k ≠ 0),
  { by_cases ki : k = i,
    { subst k,rw [visible_at hi,visible_at hi],exact el },
    by_cases kj : k = j,
    { subst k,rw [visible_at hj,visible_at hj],exact er },
    exact ⟨λ e,false.elim (or.elim (h.side d e) ki kj),
      λ e,false.elim (or.elim (h.side d e) ki kj)⟩ },
  by_cases hu : visible x y P u k = 0,
  { have hv : visible x y P v k = 0 :=
      classical.by_contradiction (λ bad,(nz.mpr bad) hu),
    exact hu.trans hv.symm },
  { exact h.equal_at ij d hu (nz.mp hu) }
end

/-- A branching failure of direct membership requires two distinct
nonzero axes. If there is a fourth legal word, use any four-word code.
Otherwise the three possibilities force disjoint tests. -/
lemma few_capacity (d : holds D y) (z : blank I ∈ D) (test : tested x)
  {k : I} (few : ¬large (x k))
  (dep : ∀ u v,x k u = x k v → visible x y P u = visible x y P v) :
  encodes (visible x y P) (available D P) :=
begin
  by_cases every : ∀ w,available D P (visible x y P w),
  { exact ⟨_,every,λ _ _ h,h⟩ },
  have fail : ∃ w,¬available D P (visible x y P w) :=
    classical.by_contradiction (λ bad,every (λ w,classical.by_contradiction
      (λ h,bad ⟨w,h⟩))),
  cases fail with w hw, cases two_axes d z hw with i h, cases h with j h,
  let a := visible x y P w i, let b := visible x y P w j,
  have ha := visible_axis d h.2.1,have hb := visible_axis d h.2.2,
  by_cases sm : narrow D P i j a b,
  { exact sm.capacity d z test h.1 (inside h.2.1) (inside h.2.2) ha hb h.2.1 h.2.2 },
  have more : ∃ v,available D P v ∧ v ≠ blank I ∧ v ≠ axis i a ∧ v ≠ axis j b,
  { by_contra no,apply sm,intros v hv, by_contra he,
    exact no ⟨v,hv,λ e,he (or.inl e),λ e,he (or.inr (or.inl e)),
               λ e,he (or.inr (or.inr e))⟩ },
  cases more with v hv,
  refine use_four (show available D P (blank I),from ⟨z,λ _ _,rfl⟩)
          ha hb hv.1 _ dep few,
  have za := axis_nonzero i h.2.1, have zb := axis_nonzero j h.2.2,
  have ab := axes_differ h.1 h.2.1 b,
  refine ⟨_,_,_,_,trivial⟩,
  { intro m, cases m with e m, { exact za e }, cases m with e m, { exact zb e },
    cases m with e m, { exact hv.2.1 e.symm }, exact false.elim m },
  { intro m,cases m with e m, { exact ab e },cases m with e m,
    { exact hv.2.2.1 e.symm },exact false.elim m },
  { intro m,cases m with e m, { exact hv.2.2.2 e.symm },exact false.elim m },
  { intro m,exact false.elim m }
end

end marks
end ds
