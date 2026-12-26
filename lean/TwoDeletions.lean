/-
A single sequential score table and a family of all sets of size at most
two can generate a cube of length 2*b+2, and no longer cube. The upper
bound does not assert this for arbitrary families of VC dimension b.
-/
import .GraphWalk

namespace ds
open gw
namespace td

def table := ℕ → ℕ → bool

def score (p : table) (y : word) : ℕ → ℕ
| 0 := 0
| (n+1) := if y n = p n (score n) then (score n).succ else score n

def serves (p : table) (n b : ℕ) :=
  onto n (λ a, wt a n ≤ 2) (λ y, score p y n ≤ b)

def mix (n : ℕ) (x a y : word) :=
  ∀ i, i < n → (x i = tt ↔ a i = tt ∨ y i = tt)

/-- Any answer using at most k first-family positions must incur at
least c matches against this prefix. -/
def req (p : table) (n : ℕ) (x : word) (k c : ℕ) :=
  ∀ a y, mix n x a y → wt a n ≤ k → c ≤ score p y n

def triple (p : table) (n u v w : ℕ) :=
  ∃ x, req p n x 0 u ∧ req p n x 1 v ∧ req p n x 2 w

def setbit (x : word) (n : ℕ) (d : bool) : word :=
  λ i, if i = n then d else x i

variables {p : table} {n k c l u v w i j : ℕ} {a x y : word} {d : bool}

lemma initial (p : table) : triple p 0 0 0 0 :=
  ⟨zero,λ a y _ _, nat.zero_le _,λ a y _ _, nat.zero_le _,λ a y _ _, nat.zero_le _⟩

lemma weaken (h : req p n x k c) (e : l ≤ c) : req p n x k l :=
  λ a y hm hw, le_trans e (h a y hm hw)

lemma old (h : mix (n+1) (setbit x n d) a y) : mix n x a y :=
begin
  intros i hi,
  have g := h i (lt_trans hi (nat.lt_succ_self _)),
  have u : setbit x n d i = x i := if_neg (ne_of_lt hi),
  rw u at g, exact g
end

lemma last (h : mix (n+1) (setbit x n d) a y) :
    (d = tt ↔ a n = tt ∨ y n = tt) :=
begin
  have g := h n (nat.lt_succ_self _),
  have u : setbit x n d n = d := if_pos rfl,
  rw u at g, exact g
end

lemma one_more (p : table) (y : word) (n : ℕ) :
    score p y n ≤ score p y (n+1) :=
begin
  rw score, by_cases e : y n = p n (score p y n),
  { rw if_pos e, exact nat.le_succ _ }, { rw if_neg e }
end

lemma wt_back (a : word) (n : ℕ) : wt a n ≤ wt a (n+1) :=
begin
  rw wt, by_cases f : a n = tt,
  { rw if_pos f, exact nat.le_succ _ },
  { rw if_neg f }
end

lemma keep (h : req p n x k c) (d : bool) :
    req p (n+1) (setbit x n d) k c :=
  λ a y hm hw, le_trans (h a y (old hm) (le_trans (wt_back a n) hw))
    (one_more p y n)

/-- A desired new match can be avoided only by paying at this bit.
The stronger requirement at the preceding budget then suffices. -/
lemma move (h : req p n x k c) (e : d = p n c)
    (pay : d = tt → ∀ r, r+1 = k → req p n x r (c+1)) :
    req p (n+1) (setbit x n d) k (c+1) :=
begin
  intros a y hm hw,
  have f := last hm,
  have g := old hm,
  by_cases z : y n = d,
  { have m := h a y g (le_trans (wt_back a n) hw),
    cases lt_or_eq_of_le m with t t,
    { exact le_trans t (one_more p y n) },
    { rw [score,← t,z,e,if_pos rfl] } },
  have a1 : a n = tt ∧ d = tt :=
  begin
    cases ea : a n; cases ed : d; cases ey : y n;
    rw [ea,ed,ey] at f; rw [ed,ey] at z; simp at f z ⊢; assumption
  end,
  rw [wt,if_pos a1.1] at hw,
  cases k with r,
  { exact false.elim (nat.not_succ_le_zero _ hw) },
  { exact le_trans (pay a1.2 r rfl a y g (nat.le_of_succ_le_succ hw))
      (one_more p y n) }
end

lemma lead (h : req p n x 0 c) :
    req p (n+1) (setbit x n (p n c)) 0 (c+1) :=
  move h rfl (λ _ r e, false.elim (nat.succ_ne_zero _ e))

lemma move0 (h : req p n x k c) (e : p n c = ff) :
    req p (n+1) (setbit x n ff) k (c+1) :=
  move h e.symm (λ t, false.elim (by cases t))

lemma move1 (h : req p n x (k+1) c) (g : req p n x k l) (e : c < l) :
    req p (n+1) (setbit x n (p n c)) (k+1) (c+1) :=
  move h rfl (λ _ r eq, (nat.succ.inj eq).symm ▸ weaken g e)

/-- The state with one high score and two low scores. -/
def Z (p : table) (n i j : ℕ) := triple p n i j j

/-- The state with two high scores and one low score. -/
def W (p : table) (n i j : ℕ) := triple p n i i j

lemma growZ (g : Z p n i j) : Z p (n+1) (i+1) j :=
begin
  cases g with x t,
  exact ⟨_,lead t.1,keep t.2.1 _,keep t.2.2 _⟩
end

lemma growW (g : W p n i j) (e : j < i) : W p (n+1) i (j+1) :=
begin
  cases g with x t,
  exact ⟨_,keep t.1 _,keep t.2.1 _,move1 t.2.2 t.2.1 e⟩
end

/-- At the outer edge we can either advance the lower bound on both
low scores, or advance the high scores of the neighbouring state. -/
lemma edge (g : Z p n (i+1) j) (e : j < i+1)
    (w : j < i → W p n i j) :
    W p (n+1) (i+1) j ∨ Z p (n+1) (i+1) (j+1) :=
begin
  cases lt_or_eq_of_le (nat.le_of_lt_succ e) with l l,
  { cases w l with x t,
    cases a : p n i,
    { exact or.inl ⟨_,move0 t.1 a,move0 t.2.1 a,keep t.2.2 _⟩ },
    cases b : p n j,
    { cases g with y u,
      exact or.inr ⟨_,keep u.1 _,move0 u.2.1 b,move0 u.2.2 b⟩ },
    have s := lead t.1,
    have r := move1 t.2.2 t.2.1 l,
    rw a at s, rw b at r,
    exact or.inr ⟨_,s,keep (weaken t.2.1 l) _,r⟩ },
  { subst j, cases g with x t,
    exact or.inl ⟨_,keep t.1 _,move1 t.2.1 t.1 (nat.lt_succ_self _),keep t.2.2 _⟩ }
end

def front (p : table) (n h l : ℕ) :=
  Z p n h l ∧
  ∀ i j, i+j+1 = n → j < i → i < h → W p n i j

lemma inner (g : front p n u v) (e : i+j+1 = n+1) (a : j < i) (s : i < u)
    (b : n = u+v) : W p (n+1) i j :=
begin
  have t : i+j = n := nat.succ.inj e,
  cases j with k,
  { rw [nat.add_zero,b] at t,
    exact false.elim (not_le_of_gt s (eq.subst t.symm (nat.le_add_right u v))) },
  { exact growW (g.2 i k t (lt_trans (nat.lt_succ_self _) a) s)
      (lt_trans (nat.lt_succ_self _) a) }
end

lemma push (g : front p n u v) (e : n = u+v) (l : v ≤ u)
    (f : v < u → W p (n+1) u v) : front p (n+1) (u+1) v :=
begin
  refine ⟨growZ g.1,_⟩,
  intros i j q r s,
  cases lt_or_eq_of_le (nat.le_of_lt_succ s) with a a,
  { exact inner g q r a e },
  { subst i,
    have b := nat.succ.inj q,
    have c := nat.add_left_cancel (eq.trans b e),
    subst j, exact f r }
end

lemma all_front (p : table) (n : ℕ) :
    ∃ h l, n = h+l ∧ l ≤ h ∧ front p n h l :=
begin
  induction n with n ih,
  { exact ⟨0,0,rfl,nat.le_refl _,initial p,λ i j e a s,
      false.elim (nat.not_lt_zero _ s)⟩ },
  cases ih with h t, cases t with l r,
  cases r with e u, cases u with le g,
  cases lt_or_eq_of_le le with a a,
  { cases h with i, { exact false.elim (nat.not_lt_zero _ a) },
    have w : l < i → W p n i l :=
      λ d, g.2 i l (by rw [e,nat.succ_add]) d (nat.lt_succ_self _),
    cases edge g.1 a w with v v,
    { exact ⟨i.succ.succ,l,by rw [e,nat.succ_add i.succ],
        le_trans le (nat.le_succ _),push g e le (λ _,v)⟩ },
    { refine ⟨i.succ,l+1,by rw [e,nat.add_succ],a,v,_⟩,
      exact λ j k t d s, inner g t d s e } },
  { exact ⟨h+1,l,by rw [e,nat.succ_add],le_trans le (nat.le_succ _),
      push g e le (λ d, false.elim (ne_of_lt d a))⟩ }
end

lemma finish (p : table) (b : ℕ) :
    W p ((b+1)+(b+1)) (b+1) b :=
begin
  cases all_front p ((b+1)+(b+1)) with h t,
  cases t with l r,
  cases r with e u, cases u with le g,
  have ge : b+1 ≤ h :=
  begin
    apply le_of_not_gt, intro d,
    exact (ne_of_lt (nat.add_lt_add d (lt_of_le_of_lt le d))) e.symm
  end,
  cases lt_or_eq_of_le ge with a a,
  { exact g.2 (b+1) b rfl (nat.lt_succ_self _) a },
  { subst h, have f := nat.add_left_cancel e, subst l,
    cases g.1 with x m,
    exact ⟨x,m.1,m.2.1,weaken m.2.2 (nat.le_succ _)⟩ }
end

lemma restrict_score (p : table) (y : word) (e : i ≤ n) :
    score p y i ≤ score p y n :=
begin
  induction e with n e ih, { exact le_refl _ },
  exact le_trans ih (one_more p y n)
end

lemma restrict_wt (a : word) (e : i ≤ n) : wt a i ≤ wt a n :=
begin
  induction e with n e ih, { exact le_refl _ },
  exact le_trans ih (wt_back a n)
end

lemma upper (p : table) (n b : ℕ) (g : serves p n b) : n ≤ b+b+2 :=
begin
  apply le_of_not_gt, intro d,
  have hn : (b+1)+(b+1)+1 ≤ n := by rw [nat.add_succ,nat.succ_add]; exact d,
  cases growW (finish p b) (nat.lt_succ_self _) with x t,
  cases g x with a s, cases s with y r,
  have e := t.2.2 a y (λ i hi, r.2.2 i (lt_of_lt_of_le hi hn))
    (le_trans (restrict_wt a hn) r.1),
  exact nat.not_succ_le_self b (le_trans e (le_trans (restrict_score p y hn) r.2.1))
end

lemma force (h : ∀ i, i < n → a i = tt → y i = p i (wt a i)) :
    wt a n ≤ score p y n :=
begin
  induction n with n ih,
  { exact nat.le_refl _ },
  have g := ih (λ i l, h i (lt_trans l (nat.lt_succ_self _))),
  rw [wt, score],
  by_cases f : a n = tt,
  { rw if_pos f, by_cases e : y n = p n (score p y n),
    { rw if_pos e, exact nat.succ_le_succ g },
    { rw if_neg e, apply lt_of_le_of_ne g, intro t,
      apply e, rw [← t], exact h n (nat.lt_succ_self _) f } },
  { rw if_neg f, by_cases e : y n = p n (score p y n),
    { rw if_pos e, exact le_trans g (nat.le_succ _) },
    { rw if_neg e, exact g } }
end

lemma cap (p : table) (n b : ℕ) : bound n (λ y, score p y n ≤ b) b :=
begin
  intros s h, cases h (λ i, p i (wt s i)) with y t,
  refine le_trans _ t.1,
  apply force, exact t.2
end

/-- Prefix the reflecting walk by one bit paid on the first side. -/
def start : table
| 0 _ := tt
| (i+1) z := test i z

def put (v : bool) (x : word) : word
| 0 := v
| (i+1) := x i

lemma start_score (y : word) (n : ℕ) : score start (put ff y) (n+1) = hit y n :=
begin
  induction n with n ih, { refl },
  rw [score,put,start,ih,hit]
end

lemma put_wt (d : bool) (a : word) (n : ℕ) :
    wt (put d a) (n+1) ≤ (wt a n).succ :=
begin
  induction n with n ih,
  { cases d, { exact nat.zero_le 1 }, { exact nat.le_refl 1 } },
  have m : wt a (n+1) = if a n = tt then (wt a n).succ else wt a n := by rw wt,
  rw [m,wt,put],
  by_cases e : a n = tt,
  { rw [if_pos e,if_pos e], exact nat.succ_le_succ ih },
  { rw [if_neg e,if_neg e], exact ih }
end

lemma lower (b : ℕ) : serves start (b+b+2) b :=
begin
  intro x,
  cases odd_cover b (b+b+1) rfl (λ i, x (i+1)) with a h, cases h with y t,
  refine ⟨put (x 0) a,put ff y,_,_,_⟩,
  { exact le_trans (put_wt _ _ _) (nat.succ_le_succ t.1) },
  { change score start (put ff y) (b+b+1+1) ≤ b, rw start_score, exact t.2.1 },
  { intros i e, cases i with j,
    { change x 0 = tt ↔ x 0 = tt ∨ ff = tt, simp },
    { exact t.2.2 j (nat.lt_of_succ_lt_succ e) } }
end

end td

theorem two_deletions (b : ℕ) :
    (∀ n p, td.serves p n b → n ≤ b+b+2) ∧
    (∀ n p, bound n (λ y, td.score p y n ≤ b) b) ∧
    bound (b+b+2) (λ a, wt a (b+b+2) ≤ 2) 2 ∧
    td.serves td.start (b+b+2) b :=
  ⟨λ n p, td.upper p n b,λ n p, td.cap p n b,sparse _ _,td.lower b⟩

end ds
