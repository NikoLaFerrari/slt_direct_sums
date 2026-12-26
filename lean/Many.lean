/-
Exact interval for an arbitrary finite nonempty product of ordinary
DS classes with prescribed positive marginal dimensions.
-/
import .AddMany
noncomputable theory
namespace ds
variables {J : Type} {s : J} {l : list J} {F : J → family} {m : ℕ} {k : J → ℕ}

theorem many_above_sum (h : covers s l) (d : ∀ j,k j ≤ k s)
  (u : many_sum k s l ≤ m) (v : m ≤ many_max k s l) : attained k m :=
begin
  cases nat.le.dest u with n hn, rw [←hn,top_eq] at v,
  cases split_total h.1 (nat.le_of_add_le_add_left v) with w hw,
  let t := put w s (k s),
  have ts : t s = k s := put_self _ _ _,
  have below : ∀ j,t j ≤ k j,
  { intro j, by_cases e : j = s, { subst j, exact le_of_eq ts },
    { dsimp only [t], rw put_ne _ _ e, exact hw.1 _ } },
  have big : ∀ j,t j ≤ t s := λ j,ts.symm ▸ le_trans (below j) (d j),
  have sum : total l t = n,
  { rw ←hw.2, exact total_eq (λ j hj,put_ne _ _ (λ e,h.2.1 (e ▸ hj))) },
  cases many_sharp h big with G hG,
  have base : with_anchors t (many_sum t s l + n),
  { rw [←sum,←top_eq], exact ⟨G,hG.1,hG.2.1,hG.2.2.2⟩ },
  rw ←hn, exact (raise_all h below base).drop
end

def many_range (k : J → ℕ) (s : J) (l : list J) (m : ℕ) :=
  many_min k s l ≤ m ∧ m ≤ many_max k s l

theorem many_spectrum (h : covers s l) (d : ∀ j,k j ≤ k s) (m : ℕ) :
  (∀ F : J → family, (∀ j,(F j).dim (k j+1)) → (tensor F).dim m → many_range k s l m) ∧
  (many_range k s l m → attained k m) :=
begin
  split,
  { intros G g c, exact ⟨c.2 _ (many_lower h (λ j,(g j).1)),many_upper h (λ j,(g j).2) _ c.1⟩ },
  { intro u, cases le_total m (many_sum k s l) with low high,
    { exact many_through_sum h d u.1 low },
    { exact many_above_sum h d high u.2 } }
end

/-- All factors may have infinite domains, alphabets and index types.
    All dimensions in the interval have finite examples. The largest
    value can be attained by identical factors at equal dimensions. -/
theorem many {J : Type} (s : J) (l : list J) (h : covers s l) :
  (∀ k : J → ℕ, (∀ j,k j ≤ k s) →
    (∀ m : ℕ,
      (∀ F : J → family, (∀ j,(F j).dim (k j+1)) → (tensor F).dim m → many_range k s l m) ∧
      (many_range k s l m → attained k m)) ∧
    (∀ F : J → family, (∀ j,(F j).at_most (k j+1)) →
      (tensor F).at_most (many_max k s l)) ∧
    (∃ F : J → family, instance_of F k ∧ (∀ j, anchor (F j)) ∧
      (∀ x y,k x = k y → F x = F y) ∧ (tensor F).dim (many_max k s l))) ∧
  (∀ n : ℕ, ∃ F : family, F.finite ∧ F.inhabited ∧ anchor F ∧ F.dim (n+1) ∧
    (tensor (λ _ : J,F)).dim (l.length*(n*2+1)+(n+1))) :=
  ⟨λ k d,⟨many_spectrum h d,λ F,many_upper h,many_sharp h d⟩,power_sharp h⟩

end ds
