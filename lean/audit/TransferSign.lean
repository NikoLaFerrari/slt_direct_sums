/-
Deleting one observation keeps the centering at the original sample
size. Only a gap in [-2,0] allows two insertions to select opposite signs.
-/
import .TransferTest

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

open function
variables {I Z H : Type} [fintype Z] [fintype I] [fintype H] [nonempty H]
variables {T : H → Z → ℝ} {p r : Z → ℝ} {x : Z} {h b a : ℝ} {z : I → Z} {s : bool}

def partial_score (T : H → Z → ℝ) (p : Z → ℝ) (i : I) (z : I → Z) (j : H) :=
   centered T p z j-T j (z i)

def top (T : H → Z → ℝ) (p : Z → ℝ) (i : I) (z : I → Z) (s : bool) :=
   peak (λ j,sign s*partial_score T p i z j)

def gap (T : H → Z → ℝ) (p : Z → ℝ) (i : I) (z : I → Z) :=
   top T p i z tt - top T p i z ff

def window (d : ℝ) : ℝ := if -2≤d ∧ d≤0 then 1 else 0

lemma entry (T : H → Z → ℝ) (p : Z → ℝ) (i : I) (z : I → Z) (x : Z) (j : H) :
    centered T p (update z i x) j = partial_score T p i z j+T j x :=
by unfold partial_score centered;rw [update_total];ring

lemma winner_positive (bt : bounded T) {i : I} (w : wins T p (update z i x) tt) :
    -2 ≤ gap T p i z :=
begin
  obtain ⟨j,u⟩ := w,obtain ⟨k,v⟩ := at_peak (λ l,sign ff*partial_score T p i z l),
  have r := dominates T p (update z i x) ff k,
  have g : sign tt * partial_score T p i z j ≤ top T p i z tt := le_peak _ j,
  rw [entry] at u r,
  change top T p i z ff = sign ff*partial_score T p i z k at v,
  rw [gap,v],norm_num [sign] at g u r ⊢,
  linarith only [g,u,r,(bt j x).2,(bt k x).2]
end

lemma winner_negative (bt : bounded T) {i : I} (w : wins T p (update z i x) ff) :
    gap T p i z ≤ 0 :=
begin
  obtain ⟨j,u⟩ := w,obtain ⟨k,v⟩ := at_peak (λ l,sign tt*partial_score T p i z l),
  have r := dominates T p (update z i x) tt k,
  have g : sign ff * partial_score T p i z j ≤ top T p i z ff := le_peak _ j,
  rw [entry] at u r,
  change top T p i z tt = sign tt*partial_score T p i z k at v,
  rw [gap,v],norm_num [sign] at g u r ⊢,
  linarith only [g,u,r,(bt j x).1,(bt k x).1]
end

lemma switch (bt : bounded T) {i : I} {t : bool} (w : wins T p z t)
    (u : wins T p (update z i x) s) (c : ℝ) :
    -2*|c|*window (gap T p i z) ≤ c*(sign t-sign s) :=
begin
  have v : wins T p (update z i (z i)) t := by rwa [update_eq_self],
  have pos : 0 ≤ window (gap T p i z) := by unfold window;split_ifs;norm_num,
  have k := mul_nonneg (abs_nonneg c) pos,
  cases t; cases s,
  { linarith only [k] },
  { rw [window,if_pos (and.intro (winner_positive bt u) (winner_negative bt v))],
    norm_num [sign],linarith only [le_abs_self c] },
  { rw [window,if_pos (and.intro (winner_positive bt v) (winner_negative bt u))],
    norm_num [sign],linarith only [neg_le_abs_self c] },
  { linarith only [k] }
end

end transfer
end ds_audit
