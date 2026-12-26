/-
On n=2b+1 points, a family of VC dimension at most one and a family
of VC dimension at most b generate the entire Boolean cube by unions.
Words and masks use their first n bits, with arbitrary unused tails.
-/
namespace ds
namespace gw

def word := ℕ → bool

def wt (x : word) : ℕ → ℕ
| 0 := 0
| (n+1) := if x n = tt then (wt n).succ else wt n

def test (n j : ℕ) : bool := if n ≤ j+j then tt else ff

def hit (x : word) : ℕ → ℕ
| 0 := 0
| (n+1) := if x n = test n (hit n) then (hit n).succ else hit n

def shat (n : ℕ) (H : word → Prop) (s : word) :=
  ∀ c : word, ∃ x : word, H x ∧ ∀ i, i < n → s i = tt → x i = c i

def bound (n : ℕ) (H : word → Prop) (k : ℕ) :=
  ∀ s, shat n H s → wt s n ≤ k

def onto (n : ℕ) (A B : word → Prop) :=
  ∀ x : word, ∃ a b : word, A a ∧ B b ∧
    ∀ i, i < n → (x i = tt ↔ a i = tt ∨ b i = tt)

variables {x s y : word} {n i j k : ℕ}

lemma wt_mono (h : ∀ i, i < n → s i = tt → x i = tt) : wt s n ≤ wt x n :=
begin
  induction n with n ih,
  { exact nat.le_refl _ },
  have t := ih (λ i e, h i (nat.lt_trans e (nat.lt_succ_self _))),
  rw [wt, wt],
  by_cases a : s n = tt,
  { rw [if_pos a, if_pos (h n (nat.lt_succ_self _) a)], exact nat.succ_le_succ t },
  { rw if_neg a,
    by_cases b : x n = tt,
    { rw if_pos b, exact nat.le_trans t (nat.le_succ _) },
    { rw if_neg b, exact t } }
end

/-- On every selected position force the predicted bit corresponding
to exactly as many hits as earlier selected positions. -/
lemma force (h : ∀ i, i < n → s i = tt → x i = test i (wt s i)) :
    wt s n ≤ hit x n :=
begin
  induction n with n ih,
  { exact nat.le_refl _ },
  have t := ih (λ i e, h i (nat.lt_trans e (nat.lt_succ_self _))),
  rw [wt, hit],
  by_cases a : s n = tt,
  { rw if_pos a,
    by_cases b : x n = test n (hit x n),
    { rw if_pos b, exact nat.succ_le_succ t },
    { rw if_neg b, apply lt_of_le_of_ne t,
      intro e, apply b, rw [← e], exact h n (nat.lt_succ_self _) a } },
  { rw if_neg a,
    by_cases b : x n = test n (hit x n),
    { rw if_pos b, exact nat.le_trans t (nat.le_succ _) },
    { rw if_neg b, exact t } }
end

lemma sparse (n k : ℕ) : bound n (λ x, wt x n ≤ k) k :=
begin
  intros s h, cases h (λ _,tt) with x t,
  exact nat.le_trans (wt_mono t.2) t.1
end

lemma scarce (n k : ℕ) : bound n (λ x, hit x n ≤ k) k :=
begin
  intros s h, cases h (λ i,test i (wt s i)) with x t,
  exact nat.le_trans (force t.2) t.1
end

lemma hit_same (h : ∀ i, i < n → x i = y i) : hit x n = hit y n :=
begin
  induction n with n ih,
  { refl },
  rw [hit,hit,h n (nat.lt_succ_self _),ih (λ i e,h i (nat.lt_trans e (nat.lt_succ_self _)))]
end

def flip (x : word) (k : ℕ) : word := λ i, if i = k then ff else x i
def one (k : ℕ) : word := λ i, if i = k then tt else ff

lemma off (x : word) (h : i ≠ k) : flip x k i = x i := if_neg h

lemma at_cut (x : word) (k : ℕ) : hit (flip x k) k = hit x k :=
  hit_same (λ i e, off x (ne_of_lt e))

lemma opposite (h : n < hit x n + hit x n)
    (e : hit x n + hit y n = n) (a : x n = y n) :
    hit x n.succ + hit y n.succ = n.succ :=
begin
  have t : hit y n < hit x n :=
    nat.lt_of_add_lt_add_left (show hit x n + hit y n < hit x n + hit x n,
                              from eq.subst e.symm h),
  have u : hit y n + hit y n < n :=
    lt_of_lt_of_le (nat.add_lt_add_right t _) (le_of_eq e),
  rw [hit,hit,test,test,if_pos (nat.le_of_lt h),if_neg (not_le_of_gt u),←a],
  cases x n,
  { rw [if_neg (show ff ≠ tt,by intro d; cases d),if_pos rfl,nat.add_succ,e] },
  { rw [if_pos rfl,if_neg (show tt ≠ ff,by intro d; cases d),nat.succ_add,e] }
end

/-- A positive final score admits a one-to-zero change that reflects
the score. The induction switches at the last zero. -/
lemma reflect (x : word) (n : ℕ) (h : n < hit x n + hit x n) :
    ∃ k, k < n ∧ x k = tt ∧ hit x n + hit (flip x k) n = n :=
begin
  induction n with n ih,
  { exact false.elim ((lt_irrefl 0) h) },
  by_cases a : n < hit x n + hit x n,
  { cases ih a with k t,
    exact ⟨k,nat.lt_trans t.1 (nat.lt_succ_self _),t.2.1,
      opposite a t.2.2 (off x (ne_of_gt t.1)).symm⟩ },
  have l := le_of_not_gt a,
  rw hit at h,
  by_cases c : x n = test n (hit x n),
  { rw [if_pos c,nat.succ_add,nat.add_succ] at h,
    have hi : n ≤ hit x n + hit x n :=
      nat.le_of_lt_succ (nat.lt_of_succ_lt_succ h),
    have e := le_antisymm l hi,
    rw [test,if_pos hi] at c,
    refine ⟨n,nat.lt_succ_self _,c,_⟩,
    rw [hit,hit,at_cut,c,test,if_pos hi,if_pos rfl],
    have d : flip x n n = ff := if_pos rfl,
    rw [d,if_neg (show ff ≠ tt,by intro g; cases g),nat.succ_add,e] },
  { rw if_neg c at h, exact false.elim (a (nat.lt_trans (nat.lt_succ_self _) h)) }
end

def zero : word := λ _,ff

lemma zero_wt (n : ℕ) : wt zero n = 0 :=
begin
  induction n with n ih, { refl },
  rw [wt,if_neg (show zero n ≠ tt,by intro e; cases e),ih]
end

lemma one_before (h : n ≤ k) : wt (one k) n = 0 :=
begin
  induction n with n ih, { refl },
  rw [wt,if_neg _,ih (le_trans (nat.le_succ _) h)],
  unfold one, rw if_neg (ne_of_lt (show n < k, from h)), intro e, cases e
end

lemma one_wt (k n : ℕ) : wt (one k) n ≤ 1 :=
begin
  induction n with n ih, { exact nat.zero_le _ },
  rw wt, by_cases e : n = k,
  { subst k,
    have c : one n n = tt := if_pos rfl,
    rw [if_pos c,one_before (nat.le_refl n)] },
  { have c : one k n = ff := if_neg e,
    rw [c,if_neg (show ff ≠ tt,by intro d; cases d)], exact ih }
end

lemma odd_cover (b n : ℕ) (eq : b + b + 1 = n) :
    onto n (λ x, wt x n ≤ 1) (λ x, hit x n ≤ b) :=
begin
  intro x,
  by_cases low : hit x n ≤ b,
  { refine ⟨zero,x,_,low,_⟩,
    { change wt zero n ≤ 1, rw zero_wt, exact nat.zero_le _ },
    { intros i hi, exact ⟨or.inr,λ h,h.elim (λ t,false.elim (by cases t)) id⟩ } },
  have high := lt_of_not_ge low,
  have top : n < hit x n + hit x n :=
  begin
    have d := nat.add_le_add (show b.succ ≤ hit x n,from high)
      (show b.succ ≤ hit x n,from high),
    rw [nat.succ_add,nat.add_succ] at d,
    exact lt_of_le_of_lt (le_of_eq eq.symm) (show b + b + 1 < hit x n + hit x n,from d)
  end,
  cases reflect x n top with k t,
  refine ⟨one k,flip x k,one_wt k n,_,_⟩,
  { apply le_of_not_gt, intro hh,
    have both := nat.add_le_add (show b.succ ≤ hit x n,from high)
      (show b.succ ≤ hit (flip x k) n,from hh),
    rw [nat.succ_add,nat.add_succ,t.2.2] at both, rw ←eq at both,
    exact nat.not_succ_le_self _ both },
  { intros i hi, by_cases d : i = k,
    { subst i, exact ⟨λ _,or.inl (if_pos rfl),λ _,t.2.1⟩ },
    { have u : one k i = ff := if_neg d,
      rw [u,off x d],
      exact ⟨or.inr,λ h,h.elim (λ t,false.elim (by cases t)) id⟩ } }
end

end gw
open gw

theorem graph_walk (b : ℕ) :
    ∃ A B : word → Prop, bound (b+b+1) A 1 ∧ bound (b+b+1) B b ∧
      onto (b+b+1) A B :=
  ⟨_,_,sparse (b+b+1) 1, scarce (b+b+1) b, odd_cover b _ rfl⟩

end ds
