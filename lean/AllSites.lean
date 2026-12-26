/-
Combining arbitrarily many independent constituents. All restricted
mark sets can be represented by self-maps f of the original set W,
using one fixed representative per restriction.
-/
import .SitePair
noncomputable theory
namespace ds
namespace symbols
local attribute [instance] classical.prop_decidable
variables {T W P K : Type} {R : T → T → Prop}

lemma build (sites : listed T) (marks : listed W) (o : W) (k₀ : K)
  (asym : ∀ i j,R i j → ¬R j i)
  (hyp : two_palettes W K) (l : list (test T W)) (fp : listed P) :
  ∃ A X : Type,listed A ∧ nonempty A ∧ listed X ∧
  ∃ x : A → T → W → X, selects R P x ∧ ∀ d ∈ l,reads K x d :=
begin
  induction l with d l ih,
  { refine ⟨unit,unit,listed_unit,⟨()⟩,listed_unit,λ _ _ _,(),_,_⟩,
    { intros C h, exact ⟨(),λ t w v,rfl⟩ },
    { intros d hd, cases hd } },
  cases ih with A h, cases h with X h,
  cases h with finA h, cases h with neA h, cases h with finX h,
  cases h with x hx,
  have enough := finX.funspace ((sites.funspace (marks.funspace finX)).funspace fp),
  cases hyp _ enough with B h, cases h with D h,cases h with U h,cases h with V h,
  cases h with finB h, cases h with finD h,
  cases h with finU h, cases h with finV h,
  cases h with neB h,cases h with neD h,
  cases h with u h, cases h with v h,cases h with c hc,
  cases neB with b,cases neD with e,cases neA with a,
  let y := at_pair d.1 d.2.1 d.2.2 u v,
  have sel := sel_pair d.1 d.2.1 d.2.2 u v b e asym hc.2,
  refine ⟨A × B × D,X × option U × option V,finA.prod (finB.prod finD),
         ⟨(a,b,e)⟩,finX.prod (finU.opt.prod finV.opt),
         together x y,combine o hx.1 sel,_⟩,
  intros t ht, cases ht with eq mem,
  { subst t,
    have read : reads K y d,
    { cases d with i rest, cases rest with j f, exact pair_reads i j f u v k₀ c hc.1 },
    exact read.project prod.snd prod.snd (λ _ _ _,rfl) },
  { exact (hx.2 t mem).project prod.fst prod.fst (λ _ _ _,rfl) }
end

/-- Assuming only the two-palette lemma on a fixed mark set, for any
finite coloring budget and any finite digraph without loops or opposite
arcs we can enforce selection simultaneously at all sites. The same
public symbols support the decoder for every ordered pair of sites,
two independent configurations, and every restriction of the marks. -/
theorem selection {T W P K : Type} (R : T → T → Prop)
  (sites : listed T) (marks : listed W) (o : W) (k₀ : K)
  (asym : ∀ i j,R i j → ¬R j i) (hyp : two_palettes W K) (fp : listed P) :
  ∃ A X : Type,listed A ∧ nonempty A ∧ listed X ∧
  ∃ x : A → T → W → X, selects R P x ∧ ∀ d : test T W,reads K x d :=
begin
  have fin : listed (test T W) := sites.prod (sites.prod (marks.funspace marks)),
  cases fin with l hl,cases build sites marks o k₀ asym hyp l fp with A h,
  cases h with X h,cases h with u h,cases h with b h,cases h with v h,
  cases h with x hx,exact ⟨A,X,u,b,v,x,hx.1,λ d,hx.2 d (hl d)⟩
end

end symbols
end ds
