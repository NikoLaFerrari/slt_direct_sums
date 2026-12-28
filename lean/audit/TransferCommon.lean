/-
Columns of the original class have the same success bit on each external
row. The extra columns can be arbitrary there but vanish off those rows.
-/
import .TransferCharge

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace transfer
open sparse

open function
variables {I Z H : Type} [fintype Z] [fintype I] [fintype H] [nonempty H]
variables {T : H → Z → ℝ} {p r : Z → ℝ} {x : Z} {h b a : ℝ} {z : I → Z} {s : bool}

def joint (T : H → Z → ℝ) (A G : Z → Prop) :=
   ∀ j,(∀ x,A x → T j x=flag G x) ∨ (∀ x,¬A x → T j x=0)

lemma heavier (p : Z → ℝ) (A G : Z → Prop) :
    ∃ B : Z → Prop,(∀ z,B z → A z) ∧ avg p (flag A) ≤ 2*avg p (flag B) ∧
       ((∀ z,B z → flag G z=0) ∨ (∀ z,B z → flag G z=1)) :=
begin
  let L := λ z,A z ∧ ¬G z, let R := λ z,A z ∧ G z,
  have g : flag A = (λ z,flag L z+flag R z),
  { funext z,by_cases a : A z;by_cases b : G z;simp [flag,a,b,L,R] },
  have e : avg p (flag A) = avg p (flag L) + avg p (flag R),
  { rw [g,avg_add] },
  rcases le_total (avg p (flag R)) (avg p (flag L)) with h|h,
  { exact ⟨L,λ z u,u.1,by linarith only [e,h],or.inl (λ z u,if_neg u.2)⟩ },
  { exact ⟨R,λ z u,u.1,by linarith only [e,h],or.inr (λ z u,if_pos u.2)⟩ }
end

variables {A B G : Z → Prop} {j : H}

def cost (p : Z → ℝ) (A B : Z → Prop) (z : I → Z) :=
  min (min (count B z) (len I*avg p (flag B))) (len I-count A z)

lemma basic_range (hp : law p) (bt : bounded T) (j : H) (z : I → Z) :
   (0 ≤ total (T j) z ∧ total (T j) z ≤ len I) ∧
   (0 ≤ len I*avg p (T j) ∧ len I*avg p (T j) ≤ len I) :=
begin
  have n : 0 ≤ len I := nat.cast_nonneg _,
  have l := (avg_const hp 0).symm.trans_le (avg_le hp (λ u,(bt j u).1)),
  have h := (avg_le hp (λ u,(bt j u).2)).trans_eq (avg_const hp 1),
  have k : (∑ i : I,(1:ℝ))=len I := by rw [sum_const,card_univ,nsmul_eq_mul,mul_one];refl,
  exact ⟨⟨sum_nonneg (λ i _,(bt j (z i)).1),
           (sum_le_sum (λ i _,(bt j (z i)).2)).trans_eq k⟩,
         mul_nonneg n l,(mul_le_mul_of_nonneg_left h n).trans_eq (mul_one _)⟩
end

lemma fixed_zero (hp : law p) (bt : bounded T) (f : ∀ x,B x → T j x=0)
    (A : Z → Prop) (z : I → Z) :
    |centered T p z j| ≤ len I-cost p A B z :=
begin
  have l : ∀ x,T j x+flag B x ≤ 1,
  { intro x,by_cases h : B x,
    { simp [flag,h,f x h] }, { simpa [flag,h] using (bt j x).2 } },
  have g : (∑ i : I,(T j (z i)+flag B (z i))) ≤ ∑ i : I,(1:ℝ) :=
    sum_le_sum (λ i _,l (z i)),
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at g,
  change total (T j) z+count B z ≤ len I at g,
  have w := (avg_le hp l).trans_eq (avg_const hp 1),rw [avg_add] at w,
  have n : 0 ≤ len I := nat.cast_nonneg _,
  have u := basic_range hp bt j z,
  have h : cost p A B z ≤ min (count B z) (len I*avg p (flag B)) := min_le_left _ _,
  rw [le_min_iff] at h,unfold centered,rw [abs_le],
  split;linarith only [h.1,h.2,u.1.1,u.2.1,g,mul_le_mul_of_nonneg_left w n]
end

lemma fixed_one (hp : law p) (bt : bounded T) (f : ∀ x,B x → T j x=1)
    (A : Z → Prop) (z : I → Z) :
    |centered T p z j| ≤ len I-cost p A B z :=
begin
  have l : ∀ x,flag B x ≤ T j x,
  { intro x,by_cases h : B x,
    { simp [flag,h,f x h] }, { simpa [flag,h] using (bt j x).1 } },
  have g : count B z ≤ total (T j) z := sum_le_sum (λ i _,l (z i)),
  have n : 0 ≤ len I := nat.cast_nonneg _,
  have u := basic_range hp bt j z,
  have h : cost p A B z ≤ min (count B z) (len I*avg p (flag B)) := min_le_left _ _,
  rw [le_min_iff] at h,unfold centered,rw [abs_le],
  split;linarith only [h.1,h.2,u.1.2,u.2.2,g,mul_le_mul_of_nonneg_left (avg_le hp l) n]
end

lemma outside_only (hp : law p) (bt : bounded T) (hq : avg p (flag A) ≤ 1/2)
    (nest : ∀ x,B x → A x) (f : ∀ x,¬A x → T j x=0) (z : I → Z) :
    |centered T p z j| ≤ len I-cost p A B z :=
begin
  have l : ∀ x,T j x ≤ flag A x,
  { intro x,by_cases h : A x,
    { simpa [flag,h] using (bt j x).2 }, { simp [flag,h,f x h] } },
  have g : total (T j) z ≤ count A z := sum_le_sum (λ i _,l (z i)),
  have n : 0 ≤ len I := nat.cast_nonneg _,
  have u := basic_range hp bt j z,
  have h : cost p A B z ≤ len I*avg p (flag B) :=
    (min_le_left _ _).trans (min_le_right _ _),
  have k : cost p A B z ≤ len I-count A z := min_le_right _ _,
  have t : ∀ x,flag B x ≤ flag A x :=
    by intro x;by_cases b : B x;[simp [flag,b,nest x b],simpa [flag,b] using (flag_bounds A x).1],
  unfold centered,rw [abs_le],
  split;linarith only [h,k,u.1.1,u.2.1,g,
    mul_le_mul_of_nonneg_left ((avg_le hp l).trans hq) n,
    mul_le_mul_of_nonneg_left ((avg_le hp t).trans hq) n]
end

theorem external_loss (hp : law p) (bt : bounded T) (g : joint T A G)
    (hn : 2 ≤ len I) (hq : avg p (flag A) ≤ 1/2) :
    (len I*avg p (flag A))^2/(64*(1+len I*avg p (flag A))) ≤ len I-experiment I T p :=
begin
  obtain ⟨B,h,d,e⟩ := heavier p A G,
  refine le_trans (heavy_bound hp hn hq h d) _,
  have hs : law (samples p : (I → Z) → ℝ) := sample_law hp,
  have c : ∀ z : I → Z,cost p A B z ≤ len I-score T p z,
  { intro z,rw [le_sub_comm],refine peak_le _,intro j,
    rcases g j with a|b,
    { cases e with e e,
      { exact fixed_zero hp bt (λ x hx,(a x (h x hx)).trans (e x hx)) A z },
      { exact fixed_one hp bt (λ x hx,(a x (h x hx)).trans (e x hx)) A z } },
    { exact outside_only hp bt hq h b z } },
  have v := avg_le hs c,rw [avg_sub,avg_const hs] at v,exact v
end

end transfer
end ds_audit
