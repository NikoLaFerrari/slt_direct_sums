/-
Systems of width K simultaneously encode all marginal widths up to K.
Use the same board for all equal marginal dimensions.
-/
import .Joint
noncomputable theory
namespace ds
local attribute [instance] classical.prop_decidable
variables {I J : Type} {s : J} {l : list J} {k : J → ℕ}

lemma initial {t : list I} (d : simple t) (n : ℕ) (u : n ≤ t.length) :
  ∃ v : list I, simple v ∧ v.length = n ∧ (n = t.length → v = t) :=
begin
  induction t with a t ih generalizing n,
  { have h : n = 0 := nat.eq_zero_of_le_zero u, exact ⟨[],trivial,h.symm,λ _,rfl⟩ },
  cases n with n,
  { exact ⟨[],trivial,rfl,by intro h; cases h⟩ },
  rw simple at d,
  by_cases eq : n.succ = (a::t).length,
  { exact ⟨a::t,⟨d.1,d.2⟩,eq.symm,λ _,rfl⟩ },
  { have m : n.succ ≤ t.length := nat.le_of_lt_succ (lt_of_le_of_ne u eq),
    cases ih d.2 n.succ m with v hv, exact ⟨v,hv.1,hv.2.1,λ e,false.elim (eq e)⟩ }
end

lemma eligible (d : size I (k s)) (m : ∀ j,k j ≤ k s) :
  ∃ A : I → J → Prop, (∀ i,A i s) ∧ (∀ j,size {i : I // A i j} (k j)) ∧
    ∀ x y, k x = k y → (λ i,A i x) = (λ i,A i y) :=
begin
  cases d with t ht,
  let N := {n // n ≤ t.length},
  let a := λ j,(⟨k j, show k j ≤ t.length, by rw ht.2.2; exact m j⟩ : N),
  let f := λ j : N,classical.some (initial ht.1 j.val j.property),
  have spec : ∀ j : N, simple (f j) ∧ (f j).length = j.val ∧ (j.val = t.length → f j = t) :=
    λ j,classical.some_spec (initial ht.1 j.val j.property),
  refine ⟨λ i j,i ∈ f (a j),_,_,_⟩,
  { intro i, rw (spec (a s)).2.2 ht.2.2.symm, exact ht.2.1 i },
  { intro j, have w := (spec (a j)).1.elements, rw (spec (a j)).2.1 at w, exact w },
  { intros x y eq, have e : a x = a y := subtype.eq eq, rw e }
end

def instance_of (F : J → family) (k : J → ℕ) :=
  ∀ j, (F j).finite ∧ (F j).inhabited ∧ (F j).dim (k j+1)

def attained (k : J → ℕ) (m : ℕ) :=
  ∃ F : J → family, instance_of F k ∧ (tensor F).dim m

theorem many_sharp (h : covers s l) (m : ∀ j,k j ≤ k s) :
  ∃ F : J → family, instance_of F k ∧ (∀ j, anchor (F j)) ∧
    (∀ x y,k x = k y → F x = F y) ∧ (tensor F).dim (many_max k s l) :=
begin
  cases systems (k s) with I hI, cases hI with H hH,
  cases eligible hH.1 m with A hA,
  let F := H.boards A, have r := hH.2.1, have p := hH.2.2.1, have c := hH.2.2.2,
  have d : ∀ j,(F j).dim (k j+1) := λ j,board_dim s (hA.2.1 j) r p c,
  refine ⟨F,_,_,_,system.boards_shatter h hA.2.1 r c hA.1,
     many_upper h (λ j,(d j).2)⟩,
  { exact λ j,⟨H.board_finite h.enum.finite _,positive_family (d j).1,d j⟩ },
  { exact λ j,⟨site.fixed,λ x y,rfl⟩ },
  { intros x y eq, have w := congr_arg (H.board J) (hA.2.2 x y eq), exact w }
end

theorem power_sharp (h : covers s l) (n : ℕ) :
  ∃ F : family, F.finite ∧ F.inhabited ∧ anchor F ∧ F.dim (n+1) ∧
    (tensor (λ _ : J,F)).dim (l.length*(n*2+1)+(n+1)) :=
begin
  cases @many_sharp J s l (λ _,n) h (λ j,nat.le_refl _) with F w,
  have e : (λ _ : J,F s) = F := funext (λ j,w.2.2.1 s j rfl),
  refine ⟨F s,(w.1 s).1,(w.1 s).2.1,w.2.1 s,(w.1 s).2.2,_⟩, rw e,
  have q := w.2.2.2, unfold many_max at q, rw total_const at q, exact q
end

end ds
