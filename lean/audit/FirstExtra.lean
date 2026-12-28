/-
The extra predictors come in two families. Q has 2b comparisons and
H has k witnesses. The first observation cannot distinguish their union
from Q alone when b ≥ k+12.
-/
import .FirstWords

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace one
open uniform

open sum
variables {Z B K : Type} [fintype Z] [fintype B] [fintype K]
variables {p : Z → ℝ} {U V : Z → Prop} {R : Z → Z → Prop} {t : ℝ}

def assigned (R : Z → Z → Prop) (U : Z → Prop) (q : Z → B → Prop) (n : Z → B) :=
   ∀ z,U z → ∀ u,R z u ↔ (q u (n z) ↔ q z (n z))

lemma column_count (hp : law p) (h : 4*t ≤ 1) (ch : ∀ z,U z → cheap p R t z)
    {q : Z → B → Prop} {n : Z → B} (m : assigned R U q n) :
    wt (credit p R t) U ≤ (fintype.card B:ℝ)*t^2 :=
begin
  refine named hp h ch n _,
  intros z a u b e w c d,
  rw [m z a u,e],rw [m z a w,e] at c,rw [m u b w] at d,
  by_cases k : q w (n u),
  { simp [k] at c d, exact iff_of_false d c },
  { simp [k] at c d, exact iff_of_true d c }
end

def monotone_rows (S : Z → Prop) (dir : Z → bool) (q : Z → B → Prop) :=
  ∀ z,¬S z → ∀ u,¬S u → dir z=dir u →
     (∀ x,q z x → q u x) ∨ (∀ x,q u x → q z x)

lemma rays (hp : ∀ z,0 ≤ p z) {q : Z → B → Prop} {n : Z → B} (m : assigned R U q n)
    {S : Z → Prop} {dir : Z → bool} (rows : monotone_rows S dir q) :
    wt (credit p R t) (λ z,U z ∧ ¬S z) ≤ 8*t^2 :=
begin
  let f := λ z,(dir z,if q z (n z) then tt else ff),
  have sz : (fintype.card (bool × bool):ℝ)*(2*t^2)=8*t^2 :=
    by { simp [fintype.card_prod],ring },
  rw [←sz],refine grouped_chains hp f _,
  intros z a u b e,rw [m z a.1 u,m u b.1 z],
  have d := congr_arg prod.fst e, change dir z=dir u at d,
  have k := congr_arg prod.snd e,
  change (if q z (n z) then tt else ff)=(if q u (n u) then tt else ff) at k,
  rcases rows z a.2 u b.2 d with l|l,
  { by_cases g : q z (n z);by_cases j : q u (n u);simp [g,j] at k ⊢;try {contradiction},
    { exact or.inl (l _ g) }, { exact or.inr (mt (l _) j) } },
  { by_cases g : q z (n z);by_cases j : q u (n u);simp [g,j] at k ⊢;try {contradiction},
    { exact or.inr (l _ j) }, { exact or.inl (mt (l _) g) } }
end

def singleton_rows (S : Z → Prop) (tag : Z → bool × B)
    (q : Z → bool × B → Prop) (a : Z → K → Prop) :=
  ∀ z,S z → (∀ j,q z j ↔ tag z=j) ∧ (∀ i,a z i ↔ (tag z).1=tt)

lemma balance_side {q : Z → bool × B → Prop} {a : Z → K → Prop}
    {S : Z → Prop} {tag : Z → bool × B} (rows : singleton_rows S tag q a)
    {m : Z → K} (act : assigned R V a m) {x : Z} (hx : V x) :
    ∃ b : bool,∀ z,S z → (tag z).1=b → R x z :=
begin
  by_cases h : a x (m x),
  { exact ⟨tt,λ z s e,(act x hx z).2 (iff_of_true (((rows z s).2 _).2 e) h)⟩ },
  refine ⟨ff,λ z s e,(act x hx z).2 (iff_of_false _ h)⟩,
  rw [(rows z s).2,e],simp
end


lemma singleton_credit (hp : ∀ z,0 ≤ p z) (ht : 0 ≤ t)
    {q : Z → bool × B → Prop} {a : Z → K → Prop}
    {S : Z → Prop} {tag : Z → bool × B} (rows : singleton_rows S tag q a)
    {n : Z → bool × B} (sel : assigned R U q n)
    {m : Z → K} (act : assigned R V a m) {x : Z} (hx : V x) (c : cheap p R t x) :
    wt (credit p R t) (λ z,U z ∧ S z) ≤ ((fintype.card B:ℝ)+4)*t^2 :=
begin
  obtain ⟨b,h⟩ := balance_side rows act hx,
  let L := λ z,(U z ∧ S z) ∧ (tag z).1=b,
  let W := λ z,(U z ∧ S z) ∧ (tag z).1≠b,
  have l : wt p L ≤ 2*t := (wt_mono hp (λ z (e : L z),h z e.1.2 e.2)).trans (le_of_lt c),
  have k := (small hp L R t).trans (mul_le_mul_of_nonneg_left l (by linarith only [ht])),
  have w : wt (credit p R t) W ≤ (fintype.card B:ℝ)*t^2,
  { refine grouped hp (λ z,(tag z).2) _,
    intros z d u e g,
    have sub : ∀ r s : bool,r≠b → s≠b → r=s,
    { intros r s,cases b;cases r;cases s;simp },
    have eq : tag z=tag u := prod.ext (sub _ _ d.2 e.2) g,
    rw [sel z d.1.1 u,(rows z d.1.2).1,(rows u e.1.2).1,eq] },
  rw [split _ _ (λ z,(tag z).1=b)],
  exact (add_le_add k w).trans_eq (by ring)
end

lemma extra_bound (hp : law p) (ht : 0 ≤ t) (h : 4*t ≤ 1)
    {q : Z → bool × B → Prop} {a : Z → K → Prop} {S : Z → Prop}
    {tag : Z → bool × B} {dir : Z → bool}
    (rows : singleton_rows S tag q a) (mono : monotone_rows S dir q)
    {n : Z → bool × B} (sel : assigned R U q n) (cu : ∀ z,U z → cheap p R t z)
    {m : Z → K} (act : assigned R V a m) (cv : ∀ z,V z → cheap p R t z)
    (size : fintype.card K + 12 ≤ fintype.card B) :
    wt (credit p R t) U + wt (credit p R t) V ≤ 2*(fintype.card B:ℝ)*t^2 :=
begin
  by_cases hx : ∃ x,V x,
  { obtain ⟨x,e⟩ := hx,rw [split _ U S],
    have i := singleton_credit hp.1 ht rows sel act e (cv x e),
    have k : wt (credit p R t) (λ z,U z ∧ ¬S z) ≤ 8*t^2 := rays hp.1 sel mono,
    have n : (fintype.card K:ℝ) + 12 ≤ fintype.card B := by exact_mod_cast size,
    linarith only [i,k,column_count hp h cv act,mul_le_mul_of_nonneg_right n (sq_nonneg t)] },
  have g : wt (credit p R t) V = 0 :=
    sum_eq_zero (λ z _,if_neg (λ u,hx ⟨z,u⟩)),
  rw [g,add_zero],
  simpa only [fintype.card_prod,fintype.card_bool,nat.cast_mul,nat.cast_bit0,nat.cast_one]
    using column_count hp h cu sel
end

end one
end ds_audit
