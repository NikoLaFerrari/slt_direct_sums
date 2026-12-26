/-
Counting with hidden marks, Theorem 3 of all_widths.pdf. Tracks
belong to the same group when their marks give the same partition
of the observed words. A mark may have many other components outside
the tracks currently under consideration.
-/
import .MarkCells
noncomputable theory
namespace ds
namespace marks
local attribute [instance] classical.prop_decidable
variables {W U I : Type}

def bundle (x : I → W → U) (i j : I) := matching (x i) (x j)
def groups (x : I → W → U) := {P : I → Prop // ∃ i,bundle x i = P}

variables {D : list (I → ℕ)} {P Q : I → Prop} {x : I → W → U}
          {y : U → I → ℕ} {i j : I} {w : W}

lemma bundle_eq (m : bundle x i j) : bundle x i = bundle x j :=
  funext (λ k,propext ⟨λ h,matching.next (matching.flip m) h,λ h,matching.next m h⟩)

lemma contains (p : bundle x i = P) : P i :=
  p ▸ (show bundle x i i,from matching.self _)

lemma through (p : bundle x i = P) (h : P j) : bundle x j = P :=
  (bundle_eq (show bundle x i j,from p.symm ▸ h)).symm.trans p

lemma depends (p : bundle x i = P) (u v : W) (eq : x i u = x i v) :
  visible x y P u = visible x y P v :=
begin
  funext k,by_cases pk : P k,
  { have m : matching (x i) (x k) := show bundle x i k,from p.symm ▸ pk,
    rw [visible_at pk,visible_at pk,(m u v).mp eq] },
  { exact (mask_else pk _).trans (mask_else pk _).symm }
end

lemma full_group (p : bundle x i = P) (d : holds D y) (test : tested x)
  (big : ∀ k,P k → large (x k)) (w : W) :
  available D P (visible x y P w) :=
begin
  have eq : visible x y P w = mask P (y (x i w)),
  { funext k,by_cases pk : P k,
    { rw [visible_at pk,mask_at pk],by_cases ik : i = k,
      { subst k },
      have m : matching (x i) (x k) := show bundle x i k,from p.symm ▸ pk,
      rw [diagonal (test i k ik) m (big i (contains p)) (big k pk) w] },
    { exact (mask_else pk _).trans (mask_else pk _).symm } },
  rw eq,exact d.masked _ _
end

theorem group_capacity (p : bundle x i = P) (d : holds D y) (z : blank I ∈ D)
  (test : tested x) : encodes (visible x y P) (available D P) :=
begin
  by_cases sm : ∃ k,P k ∧ ¬ large (x k),
  { cases sm with k hk,exact few_capacity d z test hk.2 (depends (through p hk.1)) },
  { have big : ∀ k,P k → large (x k) :=
      λ k pk,classical.by_contradiction (λ bad,sm ⟨k,pk,bad⟩),
    exact ⟨_,full_group p d test big,λ _ _ h,h⟩ }
end

lemma disjoint_groups (p : bundle x i = P) (q : bundle x j = Q)
  (v : I → ℕ) (u : available D P v) (t : available D Q v) (nz : v ≠ blank I) :
  P = Q :=
begin
  by_contra neq, apply nz, funext k,by_cases pk : P k,
  { have nq : ¬Q k := λ qk,neq ((through p pk).symm.trans (through q qk)),
    exact t.2 k nq },
  { exact u.2 k pk }
end

lemma cross_groups (p : bundle x i = P) (q : bundle x j = Q)
  (test : tested x) (neq : P ≠ Q) :
  star (visible x y P) (visible x y Q) :=
begin
  have ij : i ≠ j := λ eq,neq (p.symm.trans ((congr_arg (bundle x) eq).trans q)),
  have bad : ¬ matching (x i) (x j) := λ m,neq (p.symm.trans ((bundle_eq m).trans q)),
  cases alternatives (test i j ij) bad with a h, cases h with b h,
  exact ⟨a,b,λ w,or.imp (depends p w a) (depends q w b) (h w)⟩
end

def read_group (x : I → W → U) (y : U → I → ℕ) (G : groups x) :=
  visible x y G.val

lemma separated (dist : function.injective (letters x y)) (u v : W)
  (h : ∀ G,read_group x y G u = read_group x y G v) :
  u = v :=
begin
  apply dist,funext i,
  have eq : visible x y (bundle x i) u = visible x y (bundle x i) v :=
    h ⟨bundle x i,i,rfl⟩,
  have bi : bundle x i i := matching.self _,
  exact (visible_at bi _ _ u).symm.trans ((congr_fun eq i).trans (visible_at bi _ _ v))
end
end marks

open marks

/-- D lists all projected diagram words. It contains the blank and each
restriction of every mark to any set of tracks, padded by zeros. The
observed words need only have distinct visible letters and simultaneous
mark assignments satisfying the pair tests. -/
theorem hidden_count {I U W : Type} {n : ℕ} (sizeW : size W n)
  (D : list (I → ℕ)) (x : I → W → U) (y : U → I → ℕ)
  (blank_in : blank I ∈ D) (closed : holds D y)
  (cuts : tested x) (dist : function.injective (letters x y)) :
  n ≤ D.length :=
begin
  refine pack sizeW D (blank I) blank_in (separated dist) _
    (λ G : groups x,available D G.val)
    (λ _ _ h,h.1) (λ _,⟨blank_in,λ _ _,rfl⟩) _ _,
  { intros A B neq,
    cases A.property with i p,cases B.property with j q,
    exact cross_groups p q cuts (λ e,neq (subtype.eq e)) },
  { intros A B v u t nz, cases A.property with i p,cases B.property with j q,
    exact subtype.eq (disjoint_groups p q v u t nz) },
  { intro G,cases G.property with i p,exact group_capacity p closed blank_in cuts }
end

end ds
