/-
Q3, the one-observation obstruction. X, Y and H can all be infinite.
Every nonempty finite list specifies a law by a uniform choice of index.
Repetitions allow unequal rational masses. The train and test choices are
independent. The strict comparison is tested against every target h.
-/
import data.list.big_operators.basic
import tactic.linarith
import tactic.norm_num

noncomputable theory
open_locale classical
namespace ds_audit
namespace agnostic

variables {X Y H : Type}

def hit (f : X → Y) (z : X × Y) : ℕ := if f z.1 = z.2 then 1 else 0

def count (f : X → Y) (s : list (X × Y)) : ℕ := (s.map (hit f)).sum

def pairs (L : X × Y → X → Y) (s : list (X × Y)) : ℕ :=
  (s.map (λ z,count (L z) s)).sum

/-- Excess strictly below 2/7 on each rational finite law. -/
def below (T : H → X → Y) (L : X × Y → X → Y) : Prop :=
  ∀ s : list (X × Y), s ≠ [] → ∀ h,
    7 * (s.length * count (T h) s) < 2 * (s.length*s.length) + 7 * pairs L s

def obs (T : H → X → Y) (h : H) (x : X) := (x,T h x)

lemma hit_yes {f : X → Y} {z : X × Y} (h : f z.1 = z.2) : hit f z = 1 :=
  if_pos h

lemma hit_no {f : X → Y} {z : X × Y} (h : f z.1 ≠ z.2) : hit f z = 0 :=
  if_neg h

lemma hit_le (f : X → Y) (z : X × Y) : hit f z ≤ 1 :=
by { unfold hit, split_ifs, exact le_rfl, exact nat.zero_le _ }

lemma own (T : H → X → Y) (h : H) (x : X) : hit (T h) (obs T h x) = 1 :=
  hit_yes rfl

variables {T : H → X → Y} {L : X × Y → X → Y}

lemma copies (hl : below T L) (h : H) (x : X) : L (obs T h x) x = T h x :=
begin
  by_contra v,
  have no : hit (L (obs T h x)) (obs T h x) = 0 := hit_no v,
  have h₀ := hl [obs T h x] (by simp) h,
  norm_num [count,pairs,own,no] at h₀
end

lemma self (hl : below T L) (h : H) (x : X) : hit (L (obs T h x)) (obs T h x) = 1 :=
  hit_yes (copies hl h x)

lemma edge (hl : below T L) (h : H) (x y : X) :
  L (obs T h x) y = T h y ∨ L (obs T h y) x = T h x :=
begin
  by_contra v,
  have h₁ : hit (L (obs T h x)) (obs T h y) = 0 := hit_no (λ e,v (or.inl e)),
  have h₂ : hit (L (obs T h y)) (obs T h x) = 0 := hit_no (λ e,v (or.inr e)),
  have h₀ := hl [obs T h x, obs T h y] (by simp) h,
  norm_num [count,pairs,own,self hl,h₁,h₂] at h₀
end

/-- At masses 3/7,3/7,1/7 a singly covered edge forces the prediction
    from a third record, even if its label is unused by every concept. -/
lemma back (hl : below T L) (h : H) (x y : X) (z : X × Y)
  (miss : L (obs T h y) x ≠ T h x)
  (mx : L (obs T h x) z.1 ≠ z.2) (my : L (obs T h y) z.1 ≠ z.2) :
  L z x = T h x ∨ L z y = T h y :=
begin
  by_contra v,
  have h₁ : hit (L (obs T h x)) (obs T h y) = 1 :=
    hit_yes ((edge hl h x y).resolve_right miss),
  have h₂ : hit (L (obs T h y)) (obs T h x) = 0 := hit_no miss,
  have hx : hit (L (obs T h x)) z = 0 := hit_no mx,
  have hy : hit (L (obs T h y)) z = 0 := hit_no my,
  have zx : hit (L z) (obs T h x) = 0 := hit_no (λ e, v (or.inl e)),
  have zy : hit (L z) (obs T h y) = 0 := hit_no (λ e, v (or.inr e)),
  let a := obs T h x, let b := obs T h y,
  have h₀ := hl [a,a,a,b,b,b,z] (by simp) h,
  dsimp only [a,b] at h₀,
  norm_num [count,pairs,own,self hl,h₁,h₂,hx,hy,zx,zy] at h₀,
  linarith only [h₀,hit_le (L z) z,nat.zero_le (hit (T h) z)]
end

/-- Every other realized label at y must predict back to the x endpoint. -/
lemma other (hl : below T L) (h k : H) (x y : X)
  (miss : L (obs T h y) x ≠ T h x) (ne : T h y ≠ T k y) :
  L (obs T k y) x = T h x :=
begin
  have good := (edge hl h x y).resolve_right miss,
  have mx : L (obs T h x) y ≠ T k y := by rw [good]; exact ne,
  have my : L (obs T h y) y ≠ T k y := by rw [copies hl]; exact ne,
  exact (back hl h x y (obs T k y) miss mx my).resolve_right
    (by rw [copies hl]; exact ne.symm)
end

/-- Three distinct partitions would force at least three mistakes among
    the nine ordered train-test choices on a realizable law. -/
lemma triangle (hl : below T L) (h : H) (x y z : X)
  (xy : hit (L (obs T h x)) (obs T h y) + hit (L (obs T h y)) (obs T h x) ≤ 1)
  (yz : hit (L (obs T h y)) (obs T h z) + hit (L (obs T h z)) (obs T h y) ≤ 1)
  (zx : hit (L (obs T h z)) (obs T h x) + hit (L (obs T h x)) (obs T h z) ≤ 1) :
  false :=
begin
  have h₀ := hl [obs T h x,obs T h y,obs T h z] (by simp) h,
  norm_num [pairs,count,own,self hl] at h₀,
  linarith only [xy,yz,zx,h₀]
end

end agnostic
end ds_audit
