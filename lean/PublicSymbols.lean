/-
Single-mark public symbols. Sites see a query symbol and every
symbol at their predecessors. A product of two systems preserves the
selection property by using a larger finite palette on the second.
-/
import .Finite
noncomputable theory
namespace ds
namespace symbols
local attribute [instance] classical.prop_decidable

variables {T W A B X Y P U V K : Type}
variables {R : T → T → Prop}

def local_colors (R : T → T → Prop) (C : T → X → (T → W → X) → P) :=
  ∀ (t : T) (x : X) (s s' : T → W → X),
    (∀ i,R i t → s i = s' i) → C t x s = C t x s'

def selects (R : T → T → Prop) (P : Type) (x : A → T → W → X) :=
  ∀ C : T → X → (T → W → X) → P, local_colors R C →
   ∃ a : A, ∀ (t : T) (w w' : W), C t (x a t w) (x a) = C t (x a t w') (x a)

def join (s : T → W → X) (v : T → W → Y) : T → W → X × Y :=
  λ t w, (s t w,v t w)

lemma join_eq {s s' : T → W → X} {v v' : T → W → Y} {t : T}
  (h : s t = s' t) (k : v t = v' t) : join s v t = join s' v' t :=
by funext w; unfold join; rw [h,k]

def together (x : A → T → W → X) (y : B → T → W → Y) (p : A × B) :=
  join (x p.1) (y p.2)

lemma combine (o : W) {x : A → T → W → X} {y : B → T → W → Y}
  (h : selects R P x) (g : selects R (X → (T → W → X) → P) y) :
  selects R P (together x y) :=
begin
  intros C hc,
  let c₂ : T → Y → (T → W → Y) → X → (T → W → X) → P :=
    λ t v l u m, C t (u,v) (join m l),
  have h₂ : local_colors R c₂,
  { intros t v l l' eq, funext u m,
    exact hc t (u,v) (join m l) (join m l') (λ i r, @join_eq T W X Y m m l l' i rfl (eq i r)) },
  cases g c₂ h₂ with b hb,
  let c₁ : T → X → (T → W → X) → P :=
    λ t u m, C t (u,y b t o) (join m (y b)),
  have h₁ : local_colors R c₁,
  { intros t u m m' eq,
    exact hc t (u,y b t o) (join m (y b)) (join m' (y b)) (λ i r,@join_eq T W X Y m m' (y b) (y b) i (eq i r) rfl) },
  cases h c₁ h₁ with a ha,
  refine ⟨(a,b),_⟩,intros t w w',
  have e : ∀ v, C t (x a t v,y b t v) (join (x a) (y b)) =
                     c₁ t (x a t v) (x a) :=
    λ v,congr_fun (congr_fun (hb t v o) (x a t v)) (x a),
  exact (e w).trans ((ha t w w').trans (e w').symm)
end

/-- Either projection is injective on the relation. -/
def one_way (s : W → W → Prop) :=
  (∀ u v v',s u v → s u v' → v = v') ∨
  (∀ v u u',s u v → s u' v → u = u')

def two_palettes (W K : Type) :=
  ∀ P : Type,listed P → ∃ (A B U V : Type),
   listed A ∧ listed B ∧ listed U ∧ listed V ∧ nonempty A ∧ nonempty B ∧
   ∃ (x : A → W → U) (y : B → W → V) (col : U → V → K),
    (∀ a b k,one_way (λ u v,col (x a u) (y b v) = k)) ∧
    (∀ C : U → V → P,∃ a b,∀ i j,C (x a i) (y b i) = C (x a j) (y b j))

def test (T W : Type) := T × T × (W → W)

/-- The decoder reads a fixed small color from two actual public symbols.
A table (which may depend on the independent configurations) assigns a
functional relation to that color. -/
def reads (K : Type) (x : A → T → W → X) (d : test T W) :=
  ∃ color : X → X → K,∀ a b : A,∃ table : K → W → W → Prop,
  (∀ k,one_way (table k)) ∧
  ∀ u v : W,table (color (x a d.1 u) (x b d.2.1 v)) (d.2.2 u) (d.2.2 v)

lemma reads.project {x : A → T → W → X} {y : B → T → W → Y} {d : test T W}
  (h : reads K x d) (g : B → A) (f : Y → X)
  (eq : ∀ b t w,f (y b t w) = x (g b) t w) : reads K y d :=
begin
  cases h with c hc, refine ⟨λ s t,c (f s) (f t),_⟩,
  intros b b',cases hc (g b) (g b') with tab ht,
  refine ⟨tab,ht.1,_⟩,intros u v, rw [eq,eq],exact ht.2 u v
end

end symbols
end ds
