/-
Realize all integer values between the lower endpoint and the sum, by
choosing how many factors receive a constant input.
-/
import .CountsMany
noncomputable theory
namespace ds
variables {J : Type} {s : J} {l : list J} {k t : J → ℕ} {m : ℕ}

def many_sum (k : J → ℕ) (s : J) (l : list J) := total (s :: l) (λ j,k j + 1)

lemma top_eq (k : J → ℕ) (s : J) (l : list J) :
  many_max k s l = many_sum k s l + total l k :=
begin
  have e : (λ j,k j * 2 + 1) = (λ j,k j + 1 + k j),
  { funext j, rw [nat.mul_succ,nat.mul_one,nat.add_right_comm] },
  rw [many_max,e,total_add,many_sum,total,nat.add_comm _ (k s+1),←nat.add_assoc (k s+1)]
end

lemma split_total (h : simple l) (d : m ≤ total l k) :
  ∃ t : J → ℕ, (∀ j, t j ≤ k j) ∧ total l t = m :=
begin
  induction l with j l ih generalizing m,
  { exact ⟨λ _,0,λ _,nat.zero_le _,(nat.eq_zero_of_le_zero d).symm⟩ },
  rw simple at h, rw total at d,
  have aux : ∃ a b, a ≤ k j ∧ b ≤ total l k ∧ a+b=m,
  { cases le_total m (k j) with small big,
    { exact ⟨m,0,small,nat.zero_le _,rfl⟩ },
    { cases nat.le.dest big with b hb, rw ←hb at d,
      exact ⟨k j,b,nat.le_refl _,nat.le_of_add_le_add_left d,hb⟩ } },
  cases aux with a ha, cases ha with b hb,
  cases ih h.2 hb.2.1 with t ht,
  refine ⟨put t j a,_,_⟩,
  { intro x, by_cases e : x = j, { subst x, rw put_self, exact hb.1 },
    { rw put_ne _ _ e, exact ht.1 _ } },
  { have same : total l (put t j a) = total l t :=
      total_eq (λ x hx,put_ne _ _ (λ e,h.1 (e ▸ hx))),
    rw [total,put_self,same,ht.2,hb.2.2] }
end

theorem many_through_sum (h : covers s l) (d : ∀ j,k j ≤ k s)
  (u : many_min k s l ≤ m) (v : m ≤ many_sum k s l) :
  attained k m :=
begin
  let base := total (s::l) k,
  let c := total (s::l) (λ _,1),
  have b : base ≤ m := le_trans (le_max_right _ _) u,
  have a : k s+1 ≤ m := le_trans (le_max_left _ _) u,
  cases nat.le.dest b with n hn,
  have t : n ≤ c,
  { apply nat.le_of_add_le_add_left, rw ←hn at v, rw [many_sum,total_add] at v, exact v },
  cases split_total (show simple (s::l),from ⟨h.2.1,h.1⟩) t with w hw,
  have y := small_many h d hw.1,
  have e : total (s::l) (λ j,k j + w j) = m := by rw [total_add,hw.2]; exact hn,
  rw [e,max_eq_right a] at y, exact y
end

end ds
