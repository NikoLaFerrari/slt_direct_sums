/-
One labeled observation in a direct square. Two and three point laws
already give the universal 1/3 lower test when some pair agrees.
-/
import .AgnosticLower

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

variables {v : ℝ}

lemma reward_le (f : X → Y) (z : X × Y) : (hit f z:ℝ) ≤ 1 :=
by exact_mod_cast hit_le f z

/-- Two correct labels of one comparator must predict each other in at
least one direction. No restriction on the other outputs of L is needed. -/
lemma cross (g : guarantee T L v) (hv : v < 1/2) (h : H) (x y : X) :
    L (obs T h x) y = T h y ∨ L (obs T h y) x = T h x :=
begin
  by_contra miss,
  have no₁ : hit (L (obs T h x)) (obs T h y) = 0 := hit_no (λ e,miss (or.inl e)),
  have no₂ : hit (L (obs T h y)) (obs T h x) = 0 := hit_no (λ e,miss (or.inr e)),
  have e := unit_bound g [obs T h x,obs T h y] h,
  norm_num [pairs,count,own,no₁,no₂] at e,
  linarith only [hv,e,reward_le (L (obs T h x)) (obs T h x),
                 reward_le (L (obs T h y)) (obs T h y)]
end

/-- When a common observation misses both axes of a comparator, the
two remaining cross predictions must both be correct below 1/3. -/
lemma both_cross (g : guarantee T L v) (hv : v < 1/3) (h : H) (z x y : X)
  (mx : L (obs T h z) x ≠ T h x) (my : L (obs T h z) y ≠ T h y) :
    L (obs T h x) y = T h y :=
begin
  by_contra miss,
  have no₁ : hit (L (obs T h z)) (obs T h x) = 0 := hit_no mx,
  have no₂ : hit (L (obs T h z)) (obs T h y) = 0 := hit_no my,
  have no₃ : hit (L (obs T h x)) (obs T h y) = 0 := hit_no miss,
  have e := unit_bound g [obs T h z,obs T h x,obs T h y] h,
  norm_num [pairs,count,own,no₁,no₂,no₃] at e,
  linarith only [hv,e,reward_le (L (obs T h z)) (obs T h z),
     reward_le (L (obs T h x)) (obs T h x),reward_le (L (obs T h x)) (obs T h z),
     reward_le (L (obs T h y)) (obs T h x),reward_le (L (obs T h y)) (obs T h z),
     reward_le (L (obs T h y)) (obs T h y)]
end

/-- Forbidden grid. The four targets realize both choices on each of
two axes and a common labeled anchor, even for an improper learner. -/
theorem anchored_grid (g : guarantee T L v) (z x y : X) (w : Y)
  (a b : bool → Y) (ea : a ff ≠ a tt) (eb : b ff ≠ b tt)
  (grid : ∀ i j, ∃ h, T h z=w ∧ T h x=a i ∧ T h y=b j) : 1/3 ≤ v :=
begin
  by_contra bad,
  have hv : v < 1/3 := lt_of_not_ge bad,
  have arrow : ∀ i j, L (x,a i) y = b j ∨ L (y,b j) x = a i,
  { intros i j, obtain ⟨h,_,hx,hy⟩ := grid i j,
    simpa [obs,hx,hy] using cross g (by linarith) h x y },
  have choose : ∀ (c : bool → Y), c ff ≠ c tt → ∀ u, ∃ i k, u ≠ c i ∧ c i ≠ c k,
  { intros c ne u, by_cases e : u = c ff,
    { exact ⟨tt,ff,e.symm ▸ ne,ne.symm⟩ }, { exact ⟨ff,tt,e,ne⟩ } },
  obtain ⟨i,k,mi,eik⟩ := choose a ea (L (z,w) x),
  obtain ⟨j,l,mj,ejl⟩ := choose b eb (L (z,w) y),
  obtain ⟨h,hz,hx,hy⟩ := grid i j,
  have mx : L (obs T h z) x ≠ T h x := by simpa [obs,hz,hx] using mi,
  have my : L (obs T h z) y ≠ T h y := by simpa [obs,hz,hy] using mj,
  have ij : L (x,a i) y = b j := by simpa [obs,hx,hy] using both_cross g hv h z x y mx my,
  have ji : L (y,b j) x = a i := by simpa [obs,hx,hy] using both_cross g hv h z y x my mx,
  have il := (arrow i l).resolve_left (λ e,ejl (ij.symm.trans e)),
  have kj := (arrow k j).resolve_right (λ e,eik (ji.symm.trans e)),
  exact (arrow k l).elim (λ e,ejl (kj.symm.trans e)) (λ e,eik (il.symm.trans e))
end

end agnostic
end ds_audit
