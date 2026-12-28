/-
The error patterns of a product are exactly the unions. Inputs on the two
sides can repeat independently. The final bound applies even to partial coverage.
-/
import .GraphLabels

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace graph

variables {X Y H Z W D : Type} {N : finset ℕ} {a b m t : ℕ}
variables {T : H → X → Y} {U : D → Z → W}

lemma pair_ne (y : Y) (w : W) (v : Y × W) :
    (y,w) ≠ v ↔ y ≠ v.1 ∨ w ≠ v.2 :=
begin
  split,
  { intro h, by_cases e : y = v.1,
    { exact or.inr (λ d,h (prod.ext e d)) }, exact or.inl e },
  { rintro (h|h) g,
    { exact h (congr_arg prod.fst g) },
    { exact h (congr_arg prod.snd g) } }
end

lemma both {x : ℕ → X × Z} {v : ℕ → Y × W} {p q : finset ℕ} {h : H} {g : D}
    (hu : realizes T N (λ i,(x i).1) (λ i,(v i).1) p h)
    (hv : realizes U N (λ i,(x i).2) (λ i,(v i).2) q g) :
    realizes (tensor T U) N x v (p ∪ q) (h,g) :=
begin
  intros i hi, unfold tensor, dsimp only,
  rw [pair_ne,hu i hi,hv i hi,mem_union]
end

lemma patterns_union (T : H → X → Y) (U : D → Z → W) (N : finset ℕ)
    (x : ℕ → X × Z) (v : ℕ → Y × W) :
    patterns (tensor T U) N x v =
      joined (patterns T N (λ i,(x i).1) (λ i,(v i).1))
             (patterns U N (λ i,(x i).2) (λ i,(v i).2)) :=
begin
  ext s, rw [pattern_iff,mem_joined], split,
  { rintro ⟨hs,⟨h,g⟩,hg⟩,
    obtain ⟨p,hp,eh⟩ := error_pattern T N (λ i,(x i).1) (λ i,(v i).1) h,
    obtain ⟨q,hq,eg⟩ := error_pattern U N (λ i,(x i).2) (λ i,(v i).2) g,
    have E : realizes (tensor T U) N x v (p ∪ q) (h,g) := both eh eg,
    have hh := union_subset (pattern_iff.mp hp).1 (pattern_iff.mp hq).1,
    refine ⟨p,hp,q,hq,_⟩, ext i, by_cases hi : i ∈ N,
    { exact (E i hi).symm.trans (hg i hi) },
    { exact iff_of_false (λ e,hi (hh e)) (λ e,hi (hs e)) } },
  { rintro ⟨p,hp,q,hq,rfl⟩,
    obtain ⟨hp',h,eh⟩ := pattern_iff.mp hp,
    obtain ⟨hq',g,eg⟩ := pattern_iff.mp hq,
    exact ⟨union_subset hp' hq',(h,g),both eh eg⟩ }
end

theorem classifier_bound (ha : at_most T a) (hb : at_most U b)
    (x : ℕ → X × Z) (v : ℕ → Y × W) (hm : 0 < m) (ht : 0 < t)
    (hs : m*t ≤ N.card) (K : ℕ) :
    2^K * (t+a).choose a * (patterns (tensor T U) N x v).card ≤
      (t+a).choose a * (growth N.card a * 2^N.card) +
      2^K * (2 * ((N.card+a).choose a *
        (cap N.card b (m*t+a) * growth (t+a) (2*K/m)))) :=
begin
  rw [patterns_union],
  exact projection_bound (budget_errors ha _ _ _) (budget_errors hb _ _ _)
    (contained _ _ _ _) (contained _ _ _ _) hm ht hs K
end

end graph
end ds_audit
