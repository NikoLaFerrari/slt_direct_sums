/-
All products from the sum through the sharp upper bound.
-/
import .Adjoin
noncomputable theory
namespace ds

def attain (a b m : ℕ) :=
  ∃ F G : family, F.finite ∧ G.finite ∧ F.inhabited ∧ G.inhabited ∧
    F.dim a ∧ G.dim b ∧ (F.product G).dim m

def anchored (a b m : ℕ) :=
  ∃ F G : family, F.finite ∧ G.finite ∧ F.inhabited ∧ G.inhabited ∧ anchor F ∧ anchor G ∧
    F.dim a ∧ G.dim b ∧ (F.product G).dim m

variables {a b k n m : ℕ} {F G : family}

lemma flip_dim (h : (F.product G).dim m) : (G.product F).dim m :=
  ⟨shatters_flip h.1,λ n hn,h.2 _ (shatters_flip hn)⟩

lemma anchored.forget (h : anchored a b m) : attain a b m :=
begin
  cases h with F h, cases h with G h, cases h with f h, cases h with g h,
  cases h with nf h, cases h with ng h, exact ⟨F,G,f,g,nf,ng,h.2.2⟩
end

lemma anchored.flip (h : anchored a b m) : anchored b a m :=
begin
  cases h with F h, cases h with G h, cases h with f h, cases h with g h,
  cases h with nf h, cases h with ng h, cases h with af h, cases h with ag h,
  exact ⟨G,F,g,f,ng,nf,ag,af,h.2.1,h.1,flip_dim h.2.2⟩
end

lemma anchored.step (h : anchored a b m) : anchored (a+1) b (m+1) :=
begin
  cases h with F h, cases h with G h, cases h with f h, cases h with g h,
  cases h with nf h, cases h with ng h, cases h with af h, cases h with ag h,
  exact ⟨F.adjoin,G,F.adjoin_finite f,g,F.adjoin_inhabited nf,ng,F.adjoin_anchor af,ag,
      F.adjoin_dim nf.1 h.1,h.2.1,add_product_dim af ag h.2.2⟩
end

lemma anchored.extra (h : anchored a b (a+b+k)) (n : ℕ) :
  anchored (a+n) b ((a+n)+b+k) :=
begin
  induction n with n ih,
  { exact h },
  { rw [nat.add_succ,nat.succ_add,nat.succ_add], exact ih.step }
end

theorem above_sum (u : k ≤ a) (v : k ≤ b) :
  anchored (a+1) (b+1) ((a+1)+(b+1)+k) :=
begin
  have base : anchored (k+1) (k+1) ((k+1)+(k+1)+k),
  { cases sharp_square k with H h, cases h with f h, cases h with nf h,
    cases h with c h, have eq : k*3+2 = (k+1)+(k+1)+k,
    { rw [nat.mul_succ,nat.mul_succ,nat.mul_one],
      change (k+k+k).succ.succ = k.succ+k.succ+k,
      rw [nat.add_succ,nat.succ_add,nat.succ_add,nat.succ_add] },
    rw ←eq, exact ⟨H,H,f,f,nf,nf,c,c,h.2.1,h.2.1,h.2.2⟩ },
  cases nat.le.dest (nat.succ_le_succ u) with x hx,
  cases nat.le.dest (nat.succ_le_succ v) with y hy,
  have left := (base.extra x).flip, rw nat.add_comm (k+1+x) (k+1) at left,
  have both := (left.extra y).flip, rw [nat.add_comm (k+1+y) (k+1+x),hx,hy] at both,
  exact both
end

/-- The positive dimensions are a+1 and b+1. This convention avoids
    truncated subtraction. The maximum is their sum plus min(a,b). -/
theorem maximum (a b : ℕ) :
  (∀ F G : family, F.at_most (a+1) → G.at_most (b+1) →
    (F.product G).at_most ((a+1)+(b+1)+min a b)) ∧
  attain (a+1) (b+1) ((a+1)+(b+1)+min a b) :=
  ⟨λ F G d e,product_upper d e,(above_sum (min_le_left _ _) (min_le_right _ _)).forget⟩

end ds
