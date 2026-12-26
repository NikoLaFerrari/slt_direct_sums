/-
One constituent system of public symbols for an arbitrary ordered pair
of sites. The coloring lemma is a hypothesis, not an axiom.
-/
import .PublicSymbols
noncomputable theory
namespace ds
namespace symbols
local attribute [instance] classical.prop_decidable

variables {T W A B P U V K : Type} {R : T → T → Prop}

def at_pair (t s : T) (f : W → W) (x : A → W → U) (y : B → W → V)
  (p : A × B) (i : T) (w : W) : option U × option V :=
  (if i = t then some (x p.1 (f w)) else none,
   if i = s then some (y p.2 (f w)) else none)

lemma pair_reads (t s : T) (f : W → W) (x : A → W → U) (y : B → W → V)
  (k₀ : K) (col : U → V → K)
  (h : ∀ a b k,one_way (λ u v,col (x a u) (y b v) = k)) :
  reads K (at_pair t s f x y) (t,s,f) :=
begin
  let c : option U → option V → K :=
     λ a b, option.cases_on a k₀ (λ u, option.cases_on b k₀ (λ v,col u v)),
  refine ⟨λ l r,c l.1 r.2,_⟩,intros a b,
  refine ⟨λ k u v,col (x a.1 u) (y b.2 v) = k,h a.1 b.2,_⟩,
  intros u v,simp [at_pair,c]
end

lemma sel_pair (t s : T) (f : W → W) (x : A → W → U) (y : B → W → V)
  (a₀ : A) (b₀ : B) (asym : ∀ i j,R i j → ¬R j i)
  (good : ∀ C : U → V → P,∃ a b,∀ i j,C (x a i) (y b i) = C (x a j) (y b j)) :
  selects R P (at_pair t s f x y) :=
begin
  intros C hc,
  have loop : ∀ i,¬R i i := λ i h,asym _ _ h h,
  let z := at_pair t s f x y,
  have agree : ∀ (i : T) (a a' : A) (b b' : B),
    (R t i → a = a') → (R s i → b = b') →
     ∀ uv,C i uv (z (a,b)) = C i uv (z (a',b')),
  { intros i a a' b b' ht hs uv, apply hc, intros j hj,funext w,
    have h₁ : (if j = t then some (x a (f w)) else none) =
               (if j = t then some (x a' (f w)) else none),
    { by_cases jt : j = t,
      { subst j,rw ht hj },
      { rw [if_neg jt,if_neg jt] } },
    have h₂ : (if j = s then some (y b (f w)) else none) =
               (if j = s then some (y b' (f w)) else none),
    { by_cases js : j = s,
      { subst j,rw hs hj },
      { rw [if_neg js,if_neg js] } },
    dsimp [z,at_pair], rw [h₁,h₂] },
  by_cases ts : t = s,
  { cases good (λ u v,C t (some u,some v) (z (a₀,b₀))) with a ha,
    cases ha with b hb, refine ⟨(a,b),_⟩,
    intros i w w',by_cases it : i = t,
    { subst i,
      have eq := agree t a a₀ b b₀ (λ h,false.elim (loop _ h))
                                (λ h,false.elim (loop _ (by rw ←ts at h; exact h : R t t))),
      change C t (z (a,b) t w) (z (a,b)) = C t (z (a,b) t w') (z (a,b)),
      rw [eq,eq],change C t (z (a,b) t w) (z (a₀,b₀)) = C t (z (a,b) t w') (z (a₀,b₀)),
      have h : ∀ u,z (a,b) t u = (some (x a (f u)),some (y b (f u))) :=
        λ u,by simp [z,at_pair,ts],
      rw [h,h],exact hb (f w) (f w') },
    { have is' : i ≠ s := λ e,it (e.trans ts.symm),
      have eq : z (a,b) i w = z (a,b) i w' := by simp [z,at_pair,it,is'],
      exact congr_arg (λ u,C i u (z (a,b))) eq } },
  have st : s ≠ t := λ e,ts e.symm,
  let L : B → A → Prop := λ b a, ∀ i j,
    C t (some (x a i),none) (z (a₀,b)) = C t (some (x a j),none) (z (a₀,b)),
  let G : A → B → Prop := λ a b, ∀ i j,
    C s (none,some (y b i)) (z (a,b₀)) = C s (none,some (y b j)) (z (a,b₀)),
  have left : ∀ b,∃ a,L b a,
  { intro b,cases good (λ u v,C t (some u,none) (z (a₀,b))) with a ha,
    cases ha with b' hb, exact ⟨a,hb⟩ },
  have right : ∀ a,∃ b,G a b,
  { intro a,cases good (λ u v,C s (none,some v) (z (a,b₀))) with a' ha,
    cases ha with b hb, exact ⟨b,hb⟩ },
  have both : ∃ a b,L b a ∧ G a b,
  { by_cases arrow : R t s,
    { cases left b₀ with a ha,cases right a with b hb,
      refine ⟨a,b,_,hb⟩,intros i j,
      have eq := agree t a₀ a₀ b b₀ (λ _,rfl) (λ h,false.elim (asym _ _ arrow h)),
      rw [eq,eq],exact ha i j },
    { cases right a₀ with b hb,cases left b with a ha,
      refine ⟨a,b,ha,_⟩,intros i j,
      have eq := agree s a a₀ b₀ b₀ (λ h,false.elim (arrow h)) (λ _,rfl),
      rw [eq,eq],exact hb i j } },
  cases both with a h, cases h with b h, refine ⟨(a,b),_⟩,
  intros i w w',
  change C i (z (a,b) i w) (z (a,b)) = C i (z (a,b) i w') (z (a,b)),
  by_cases it : i = t,
  { subst i,
    have eq := agree t a a₀ b b (λ h,false.elim (loop _ h)) (λ _,rfl),
    have h' : ∀ v,z (a,b) t v = (some (x a (f v)),none) := λ _,by simp [z,at_pair,ts],
    rw [eq,eq,h',h'],exact h.1 _ _ },
  by_cases is' : i = s,
  { subst i,
    have eq := agree s a a b b₀ (λ _,rfl) (λ h,false.elim (loop _ h)),
    have h' : ∀ v,z (a,b) s v = (none,some (y b (f v))) := λ _,by simp [z,at_pair,st],
    rw [eq,eq,h',h'],exact h.2 _ _ },
  have eq : z (a,b) i w = z (a,b) i w' := by simp [z,at_pair,it,is'],
  rw eq
end

end symbols
end ds
