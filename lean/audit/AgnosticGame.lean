/-
Q3, the deterministic cycle rule on the valid input types, constants and misses.
-/
import .AgnosticWeights

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

inductive tab
| fixed
| miss
| a
| b
| c
| d

open tab
abbreviation bits := bool × bool

def good_bit (t : bits) : tab → Prop
| fixed := true
| miss := false
| a := t.1 = ff
| b := t.1 = tt
| c := t.2 = ff
| d := t.2 = tt

def cy : tab → bits
| fixed := (ff,ff)
| miss := (ff,ff)
| a := (ff,ff)
| b := (tt,tt)
| c := (tt,ff)
| d := (ff,tt)

def points (t : bits) (m : tab) : ℝ := if good_bit t m then 1 else 0
def freq (s : list Z) (q : Z → ℝ) (r : Z → tab) (m : tab) :=
  wt s q (λ z, if r z=m then 1 else 0)

variables {s : list Z} {q : Z → ℝ} {r : Z → tab}

lemma freq_nonneg (hq : ∀ z,0 ≤ q z) (m : tab) : 0 ≤ freq s q r m :=
wt_nn s hq (λ z, by split_ifs; norm_num)

lemma by_tag (s : list Z) (q : Z → ℝ) (r : Z → tab) (f : tab → ℝ) :
  wt s q (λ z,f (r z)) =
  freq s q r fixed*f fixed+freq s q r miss*f miss+
  freq s q r a*f a+freq s q r b*f b+freq s q r c*f c+freq s q r d*f d :=
begin
  unfold freq, induction s with z s ih,
  { simp [wt_nil] },
  { simp only [wt_cons,ih], cases e : r z; simp; ring }
end
lemma mass_by_tag (s : list Z) (q : Z → ℝ) (r : Z → tab) :
  mass s q = freq s q r fixed + freq s q r miss + freq s q r a + freq s q r b +
             freq s q r c + freq s q r d :=
by simpa only [mul_one] using by_tag s q r (λ _, 1)

def direct (u A B C D : ℝ) (t : bits) :=
  u + (if t.1 then B else A) + (if t.2 then D else C)

lemma direct_success (s : list Z) (q : Z → ℝ) (r : Z → tab) (t : bits) :
  wt s q (λ z, points t (r z)) =
  direct (freq s q r fixed) (freq s q r a) (freq s q r b) (freq s q r c) (freq s q r d) t :=
begin
  rw [by_tag s q r (points t)],
  rcases t with ⟨i,j⟩,
  cases i; cases j; simp [points,good_bit,direct]
end

def cycle_points (u v A B C D : ℝ) :=
  (u+v+A+B+C+D)*u + (u+v)*(A+C) +
  A^2+B^2+C^2+D^2 + (A+B)*(C+D)

lemma cycle_success (s : list Z) (q : Z → ℝ) (r : Z → tab) :
  wt s q (λ z, wt s q (λ x,points (cy (r z)) (r x))) =
  cycle_points (freq s q r fixed) (freq s q r miss) (freq s q r a)
     (freq s q r b) (freq s q r c) (freq s q r d) :=
begin
  rw [by_tag s q r (λ m,wt s q (λ x,points (cy m) (r x)))],
  simp_rw [direct_success],
  simp [direct,cycle_points,cy], ring
end
lemma game_ineq {u v A B C D : ℝ}
  (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ A) (hb : 0 ≤ B)
  (hc : 0 ≤ C) (hd : 0 ≤ D) (t : bits)
  (ok : t ≠ (tt,tt) ∨ (u=0 ∧ v=0)) :
  4*((u+v+A+B+C+D)*direct u A B C D t) ≤
    (u+v+A+B+C+D)^2 + 4*cycle_points u v A B C D :=
begin
  have ht := add_nonneg hu hv,
  have hs := add_nonneg (add_nonneg (add_nonneg ha hb) hc) hd,
  rcases t with ⟨i,j⟩,
  cases i; cases j; simp [direct,cycle_points],
  { linarith only [sq_nonneg (2*(B+D)),sq_nonneg (A-B-(C-D)),
        mul_nonneg ht (add_nonneg (add_nonneg hs hs) ht)] },
  { linarith only [sq_nonneg (D-C-(A-B)-(u+v)),
        mul_nonneg (add_nonneg hb hc) (add_nonneg (add_nonneg hb hc) ht)] },
  { linarith only [sq_nonneg (B-A-(C-D)-(u+v)),
        mul_nonneg (add_nonneg ha hd) (add_nonneg (add_nonneg ha hd) ht)] },
  { obtain ⟨rfl,rfl⟩ := ok.resolve_left (λ h,h rfl),
    linarith only [sq_nonneg (2*(A+C)),sq_nonneg (B-A-(D-C))] }
end

lemma game_bound (s : list Z) (q : Z → ℝ) (hq : ∀ z,0 ≤ q z) (r : Z → tab)
  (t : bits) (ok : t ≠ (tt,tt) ∨ ∀ z, r z ≠ fixed ∧ r z ≠ miss) :
  4*(mass s q*wt s q (λ z, points t (r z))) ≤ (mass s q)^2 +
    4*wt s q (λ z, wt s q (λ x,points (cy (r z)) (r x))) :=
begin
  rw [direct_success,cycle_success,mass_by_tag s q r],
  have hn : ∀ m, 0 ≤ freq s q r m := freq_nonneg hq,
  refine game_ineq (hn _) (hn _) (hn _) (hn _) (hn _) (hn _) t _,
  rcases ok with h|h, { exact or.inl h },
  right, unfold freq,
  have h₁ : ∀ z, r z ≠ fixed := λ z,(h z).1,
  have h₂ : ∀ z, r z ≠ miss := λ z,(h z).2,
  simp_rw [if_neg (h₁ _), if_neg (h₂ _), wt_const], simp
end

end agnostic
end ds_audit
