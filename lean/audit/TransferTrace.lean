/-
Sharp comparison in the other direction. It suffices to realize every
subset of ordinary support rows, allowing complementation of a whole column.
-/
import .TransferCommon

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

open function
variables {I Z H : Type} [fintype Z] [fintype I] [fintype H] [nonempty H]
variables {T : H → Z → ℝ} {p r : Z → ℝ} {x : Z} {h b a : ℝ} {z : I → Z} {s : bool}

variables {A : Z → Prop}

def choices (T : H → Z → ℝ) (A : Z → Prop) :=
  ∀ U : Z → Prop,(∀ x,U x → ¬A x) → ∃ j,T j=flag U ∨ T j=(λ x,1-flag U x)

def seen (A : Z → Prop) (z : I → Z) (x : Z) := ¬A x ∧ ∃ i,z i=x
def unseen (A : Z → Prop) (z : I → Z) (x : Z) := ¬A x ∧ ¬∃ i,z i=x

lemma value_of (hp : law p) (tr : choices T A)
    {U : Z → Prop} (hu : ∀ x,U x → ¬A x) (z : I → Z) :
    |count U z - len I*avg p (flag U)| ≤ score T p z :=
begin
  obtain ⟨j,h⟩ := tr U hu,
  refine le_trans _ (le_peak (λ j,|centered T p z j|) j),
  rcases h with e|e,
  { unfold centered, rw [e],exact le_rfl },
  { unfold centered count,rw [e,avg_sub,avg_const hp,total_sub],
    have g : sparse.total (λ x : Z,(1:ℝ)) z = len I :=
      by unfold sparse.total;rw [sum_const,card_univ,nsmul_eq_mul,mul_one];refl,
    rw [g,show len I - total (flag U) z - len I*(1-avg p (flag U)) =
      -(total (flag U) z-len I*avg p (flag U)),by ring,abs_neg] }
end

lemma unseen_count (A : Z → Prop) (z : I → Z) : count (unseen A z) z = 0 :=
by refine sum_eq_zero _;intros i _; exact if_neg (λ h,h.2 ⟨i,rfl⟩)

lemma seen_count (A : Z → Prop) (z : I → Z) : count (seen A z) z = len I-count A z :=
begin
  have E : ∀ i,flag (seen A z) (z i)=1-flag A (z i),
  { intro i,have h : ∃ j,z j=z i := ⟨i,rfl⟩,
    by_cases b : A (z i);simp [flag,seen,b,h] },
  unfold count sparse.total,simp_rw [E],
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one],refl
end

lemma unseen_mass (hp : law p) (A : Z → Prop) (z : I → Z) :
    avg p (flag (unseen A z)) = 1-avg p (flag A)-avg p (flag (seen A z)) :=
begin
  have g : flag (unseen A z) = (λ x,1-flag A x-flag (seen A z) x),
  { funext x,by_cases b : A x;by_cases e : (∃ i,z i=x);simp [flag,seen,unseen,b,e] },
  rw [g,avg_sub,avg_sub,avg_const hp]
end

lemma hit_bound (hp : law p) {l : ℝ} (hl : 0 ≤ l) (sm : ∀ u,¬A u → p u ≤ l)
    (z : I → Z) :
    avg p (flag (seen A z)) ≤ len I*l :=
begin
  let f : I → Z → ℝ := λ i x,if ¬A (z i) then (if x=z i then 1 else 0) else 0,
  have B : ∀ i x,0 ≤ f i x := by intros i x;dsimp only [f];split_ifs;norm_num,
  have M : ∀ i,avg p (f i) ≤ l,
  { intro i,by_cases t : ¬A (z i),
    { unfold avg, rw [sum_eq_single (z i)],
      { simpa [f,t] using sm (z i) t },
      { intros x _ h,simp [f,h] },
      { simp } },
    { simpa [f,not_not.mp t,avg] using hl } },
  have g : ∀ x,flag (seen A z) x ≤ ∑ i,f i x,
  { intro x,unfold flag,split_ifs with h,
    { obtain ⟨a,i,e⟩ := h,
      refine le_trans _ (single_le_sum (λ j _, B j x) (mem_univ i)),
      subst x,dsimp only [f],rw [if_pos a,if_pos rfl] },
    { exact sum_nonneg (λ j _,B j x) } },
  refine (avg_le hp g).trans _,rw [avg_sum f],
  have top : (∑ i : I,l)=len I*l := by rw [sum_const,card_univ,nsmul_eq_mul];refl,
  exact (sum_le_sum (λ i _,M i)).trans_eq top
end

lemma small_or_none (A : Z → Prop) (z : I → Z) :
    count A z=0 ∨ 1 ≤ count A z :=
begin
  by_cases e : (∃ i,A (z i)),
  { obtain ⟨i,h⟩ := e,right,
    exact (show (1:ℝ)=flag A (z i),by simp [flag,h]).trans_le
      (single_le_sum (λ j _,(flag_bounds A (z j)).1) (mem_univ i)) },
  { left,exact sum_eq_zero (λ i _,if_neg (λ h,e ⟨i,h⟩)) }
end

lemma via_trace (hp : law p) (tr : choices T A) {l : ℝ} (hl : 0 ≤ l)
    (sm : ∀ u,¬A u → p u ≤ l) (z : I → Z) :
    len I-score T p z ≤ (len I)^2*l + len I*avg p (flag A)*count A z :=
begin
  have n : 0 ≤ len I := nat.cast_nonneg _,
  have top := mul_le_mul_of_nonneg_left (hit_bound hp hl sm z) n,
  rcases small_or_none A z with e|e,
  { have h := value_of hp tr (show ∀ x,seen A z x → ¬A x,from λ _ g,g.1) z,
    rw [seen_count,e] at h,rw [e],linarith only [top,(le_abs_self _).trans h] },
  { have h := value_of hp tr (show ∀ x,unseen A z x → ¬A x,from λ _ g,g.1) z,
    rw [unseen_count,unseen_mass hp] at h,
    have b := mul_le_mul_of_nonneg_left e (mul_nonneg n (freq hp A).1),
    linarith only [top,b,(neg_le_abs_self _).trans h] }
end

theorem sparse_example (hp : law p) (tr : choices T A) {l : ℝ} (hl : 0 ≤ l)
    (sm : ∀ u,¬A u → p u ≤ l) (I : Type) [fintype I] :
    len I-experiment I T p ≤ (len I)^2*(l+(avg p (flag A))^2) :=
begin
  have hg : law (samples p : (I → Z) → ℝ) := sample_law hp,
  have h := avg_le hg (via_trace hp tr hl sm),
  rw [avg_sub,avg_add,avg_const hg,avg_const hg,avg_scale,
    show avg (samples p) (count A : (I → Z) → ℝ)=len I * avg p (flag A),
      from total_mean hp (flag A)] at h,
  unfold experiment,linarith only [h]
end

end transfer
end ds_audit
