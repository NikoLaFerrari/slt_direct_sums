/-
Limits of randomized and deterministic rules along one common ultrafilter.
Predictions at different inputs can converge simultaneously. Probability mass
escaping to unused labels is put back after passage to the limit.
-/
import .AtomicLaw

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

variables {L Z Y : Type} {F : ultrafilter L}

lemma bounded_limit {f : L → ℝ} (h : ∀ᶠ i in (F : filter L), 0 ≤ f i ∧ f i ≤ 1) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ tendsto f (F : filter L) (nhds t) :=
begin
  have E : ↑(F.map f) ≤ principal (set.Icc (0:ℝ) 1),
  { rw [ultrafilter.coe_map, le_principal_iff], exact h },
  obtain ⟨t,ht,he⟩ := is_compact_Icc.ultrafilter_le_nhds _ E,
  rw [ultrafilter.coe_map] at he, exact ⟨t,ht.1,ht.2,he⟩
end

def limit_rule (F : ultrafilter L) (A : L → Z → Y → ℝ) (q : Z → Y → ℝ) :=
  ∀ z y, tendsto (λ l,A l z y) (F : filter L) (nhds (q z y))

lemma sublimit {A : L → Z → Y → ℝ}
    (h : ∀ᶠ i in (F : filter L), channel (A i)) :
    ∃ q, limit_rule F A q ∧ (∀ z y,0 ≤ q z y) ∧
        ∀ z (s : finset Y),∑ y in s,q z y ≤ 1 :=
begin
  have H : ∀ z y,∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
    tendsto (λ i,A i z y) (F : filter L) (nhds v),
  { intros z y, apply bounded_limit,
    exact h.mono (λ i hi,⟨(hi z).1 y,prob_unit (hi z) y⟩) },
  choose q hq h1 ht using H,
  refine ⟨q,ht,hq,_⟩, intros z s,
  have hs : tendsto (λ i,∑ y in s,A i z y) (F : filter L) (nhds (∑ y in s,q z y)) :=
    tendsto_finset_sum s (λ y _,ht z y),
  exact le_of_tendsto hs (h.mono (λ i hi,prob_cap (hi z) s))
end

lemma channel_limit [nonempty Y] {A : L → Z → Y → ℝ}
    (h : ∀ᶠ i in (F : filter L), channel (A i)) :
    ∃ q b, limit_rule F A q ∧ channel b ∧ ∀ z y,q z y ≤ b z y :=
begin
  obtain ⟨q,hq,h0,hs⟩ := sublimit h,
  obtain ⟨b,hb,hqb⟩ := fill_rows h0 hs,
  exact ⟨q,b,hq,hb,hqb⟩
end

lemma pure_limit [nonempty Y] (F : ultrafilter L) (A : L → Z → Y) :
    ∃ q (b : Z → Y), limit_rule F (λ i z,hit (A i z)) q ∧
      ∀ z y,q z y ≤ hit (b z) y :=
begin
  have HA : ∀ᶠ i in (F : filter L),channel (λ z, hit (A i z)) :=
    eventually_of_forall (λ i z,point_prob _),
  obtain ⟨q,hq,h0,hs⟩ := sublimit HA,
  have E : ∀ z y, q z y = 0 ∨ q z y = 1,
  { intros z y,
    have ht := hq z y,
    have cl : is_closed ({0,1} : set ℝ) :=
      is_closed_singleton.union is_closed_singleton,
    have H := cl.mem_of_tendsto ht (eventually_of_forall (λ i,show hit (A i z) y ∈
        ({0,1} : set ℝ),by { unfold hit,split_ifs; simp })),
    exact H },
  have G : ∀ z, ∃ v,∀ y,q z y ≤ hit v y,
  { intro z, by_cases H : ∃ v,q z v = 1,
    { obtain ⟨v,hv⟩ := H, refine ⟨v,λ y,_⟩,
      by_cases hy : y=v,
      { subst y, simp [hit,hv] },
      { have h := hs z {y,v}, rw [sum_insert (by simpa using hy : y ∉ ({v} : finset Y)),
          sum_singleton,hv] at h, rw [hit,if_neg hy], linarith } },
    { refine ⟨classical.arbitrary Y,λ y,_⟩, rw [(E z y).resolve_right (λ h,H ⟨y,h⟩)],
      exact (point_prob _).1 y } },
  choose b hb using G, exact ⟨q,b,hq,hb⟩
end

end atomic
end ds_audit
