/-
Tightness of a power forces tightness of all its shorter powers.
In particular one finite family works for every fixed finite range.
-/
import .Universal
noncomputable theory
namespace ds
variables {J K : Type} {s : J} {l : list J} {F G : family} {a b n m k : ℕ}

lemma covers.rest_size (h : covers s l) : size (rest s) l.length :=
begin
  have eq : (λ j : J,j ∈ l) = (λ j,j ≠ s),
  { funext j, apply propext, exact ⟨λ hj e,h.2.1 (e ▸ hj),λ ne,or.resolve_left (h.2.2 j) ne⟩ },
  have d := h.1.elements, rw eq at d, exact d
end

lemma force_tight (d : F.at_most (a+1)) (e : G.at_most (b+1))
  (h : (F.product G).shatters (a*2+1+(b+1))) : G.dim (b+1) :=
begin
  refine ⟨_,e⟩, by_contra no,
  have g : G.at_most b,
  { intros u c, exact nat.le_of_lt_succ (lt_of_le_of_ne (e _ c) (λ eq,no (by rw eq at c; exact c))) },
  have contra := upper_left d g (nat.succ_pos a) h,
  have eq : (a+1)*2+b = a*2+1+(b+1),
  { rw [nat.succ_mul, nat.add_succ, ←nat.add_assoc, nat.add_right_comm (a*2+1) 1 b] },
  rw eq at contra, exact (lt_irrefl _) contra
end

def width_power (k n : ℕ) := n*(k*2+1)+(k+1)

lemma power_bound (d : F.at_most (k+1)) (idx : size J (n+1)) :
    (tensor (λ _ : J,F)).at_most (width_power k n) :=
begin
  cases idx.choose with j, cases covers.exists idx.finite j with t ht,
  have eq := nat.succ.inj (ht.enum.agree idx),
  have u := @many_upper J (λ _,F) j t (λ _,k) ht (λ _,d),
  unfold many_max at u, rw [total_const,eq] at u, exact u
end

lemma drop_power (d : F.at_most (k+1)) (idx : size J (n+1+1)) (sub : size K (n+1))
    (p : (tensor (λ _ : J,F)).shatters (width_power k (n+1))) :
    (tensor (λ _ : K,F)).shatters (width_power k n) :=
begin
  cases idx.choose with j, cases covers.exists idx.finite j with t ht,
  have eq := nat.succ.inj (ht.enum.agree idx),
  have r := ht.rest_size, rw eq at r,
  have h := (separate_cube j (λ _,F) _).1 p,
  have w : width_power k (n+1) = k*2+1+(n*(k*2+1)+k+1),
  { unfold width_power,
    rw [nat.succ_mul, nat.add_comm (n*(k*2+1)) (k*2+1),nat.add_assoc,nat.add_succ (n*(k*2+1)) k] },
  rw w at h,
  have b := power_bound d r, unfold width_power at b, rw nat.add_succ at b,
  have below := force_tight d b h,
  unfold width_power, rw nat.add_succ,
  exact (power_reindex F sub r).shatters below.1
end

end ds

namespace ds
noncomputable theory
variables {J K : Type} {F : family} {m n k : ℕ}

theorem power_prefix (d : F.at_most (k+1)) (idx : size J (n+1)) (sub : size K (m+1))
    (h : m ≤ n) (p : (tensor (λ _ : J,F)).shatters (width_power k n)) :
    (tensor (λ _ : K,F)).dim (width_power k m) :=
begin
  refine ⟨_,power_bound d sub⟩,
  cases nat.le.dest h with v hv, clear h, subst n,
  induction v with v ih generalizing J,
  { exact (power_reindex F sub idx).shatters p },
  { cases any_size (m+v+1) with R hR,
    exact ih hR (drop_power d idx hR p) }
end

theorem finite_powers (n k : ℕ) :
    ∃ F : family,F.finite ∧ F.inhabited ∧ anchor F ∧ F.dim (k+1) ∧
      ∀ (m : ℕ) (J : Type), m ≤ n → size J (m+1) →
        (tensor (λ _ : J,F)).dim (width_power k m) :=
begin
  cases any_size (n+1) with I hI, cases hI.choose with i,
  cases covers.exists hI.finite i with l h,
  cases power_sharp h k with F w,
  have top := w.2.2.2.2.1, rw nat.succ.inj (h.enum.agree hI) at top,
  exact ⟨F,w.1,w.2.1,w.2.2.1,w.2.2.2.1,
     λ m J hm hJ,power_prefix w.2.2.2.1.2 hI hJ hm top⟩
end

end ds
