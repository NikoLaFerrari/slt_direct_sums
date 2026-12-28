/-
Expected uniform deviation in unnormalized counts. Each score is in
[0,1]. For Boolean rows this is the usual empirical correctness process.
-/
import .TransferFinite

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

open function
variables {I Z H : Type} [fintype Z] [fintype I] [fintype H] [nonempty H]

def peak (f : H → ℝ) := univ.sup' univ_nonempty f

lemma at_peak (f : H → ℝ) : ∃ a,peak f=f a :=
by obtain ⟨i,_,h⟩ := exists_mem_eq_sup' univ_nonempty f;exact ⟨i,h⟩

lemma le_peak (f : H → ℝ) (i : H) : f i ≤ peak f := le_sup' f (mem_univ i)
lemma peak_le {f : H → ℝ} {a : ℝ} (h : ∀ i,f i ≤ a) : peak f ≤ a :=
sup'_le univ_nonempty f (λ i _,h i)

def bounded (T : H → Z → ℝ) := ∀ j a,0 ≤ T j a ∧ T j a ≤ 1

def centered (T : H → Z → ℝ) (p : Z → ℝ) (z : I → Z) (j : H) :=
   total (T j) z - len I*avg p (T j)

def score (T : H → Z → ℝ) (p : Z → ℝ) (z : I → Z) :=
   peak (λ j,|centered T p z j|)

def experiment (I : Type) [fintype I] (T : H → Z → ℝ) (p : Z → ℝ) :=
   avg (samples p) (score T p : (I → Z) → ℝ)

def sign (s : bool) : ℝ := if s then 1 else -1

def wins (T : H → Z → ℝ) (p : Z → ℝ) (z : I → Z) (s : bool) :=
   ∃ j,score T p z = sign s * centered T p z j

lemma dominates (T : H → Z → ℝ) (p : Z → ℝ) (z : I → Z) (s : bool) (j : H) :
    sign s*centered T p z j ≤ score T p z :=
begin
  refine le_trans _ (le_peak (λ j,|centered T p z j|) j),
  cases s;simp [sign,le_abs_self,neg_le_abs_self]
end

lemma choose_sign (T : H → Z → ℝ) (p : Z → ℝ) (z : I → Z) :
    ∃ s,wins T p z s :=
begin
  obtain ⟨j,h⟩ := at_peak (λ j,|centered T p z j|),
  rcases le_total 0 (centered T p z j) with a|a,
  { exact ⟨tt,j,by simpa [sign,score,abs_of_nonneg a] using h⟩ },
  { exact ⟨ff,j,by simpa [sign,score,abs_of_nonpos a] using h⟩ }
end

lemma update_total (f : Z → ℝ) (z : I → Z) (i : I) (a : Z) :
    total f (update z i a) = total f z-f (z i)+f a :=
begin
  unfold sparse.total,
  rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ (λ j,f (z j)) (mem_univ i)],
  dsimp only,rw [update_same,add_sub_cancel],
  refine congr_arg (λ v,v+f a) (sum_congr rfl _),intros j h,
  rw [update_noteq (mem_erase.mp h).1]
end

lemma stable_score {T : H → Z → ℝ} (bt : bounded T) (p : Z → ℝ) :
   stable (score T p : (I → Z) → ℝ) 1 :=
begin
  intros i z a b,
  obtain ⟨s,j,h⟩ := choose_sign T p (update z i a),
  have k := dominates T p (update z i b) s j,
  rw [h],
  unfold centered at *,
  rw [update_total],rw [update_total] at k,
  cases s;norm_num [sign] at k ⊢;linarith only [k,(bt j a).1,(bt j b).1,(bt j a).2,(bt j b).2]
end

end transfer
end ds_audit
