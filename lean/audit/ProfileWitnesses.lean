/-
Explicit attaining pairs on a common two-point input space. The labels
outside the class still belong to the adversary's observation alphabet.
-/
import .ProfileDistances

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve
open symbol

variables {Y H : Type} {d r : ℝ} {n : ℕ}

lemma initial [nontrivial H] (e : H ↪ Y) (b : H) (h : gap Y d) :
    close_at (everywhere e) (anchored e b) 1 d :=
begin
  have B := switches e b,
  have A := first_price (name_change e) (input_unique e) h,
  have v := (single_values _ B.2.2).2.2.1 (not_all B) (or.inl B.1),
  refine ⟨_,_,A.1,v.1,_⟩,
  rw [sub_sub_cancel,abs_of_nonneg (gap_nonneg h)]
end

lemma binary_square (e : bool ↪ Y) (h : gap Y d) :
    close_at (tensor (everywhere e)) (tensor (anchored e ff)) 1 (enhanced d) :=
begin
  have B := switches e ff,
  have A := first_price (change_pair (name_change e)) (identifies_product (input_unique e))
    (tensor_gap h),
  have few : ¬at_least_three (anchored e ff),
  { rintro ⟨i,j,k,p,q,r⟩, cases i;cases j;cases k;contradiction },
  have v := ((square_values _ B.2.2).2.2 B).1 few,
  refine ⟨_,_,A.1,v.1,_⟩,
  rw [show (1:ℝ)/3-(1/4-4*d^2)=enhanced d,by unfold enhanced;ring,
    abs_of_nonneg ((gap_nonneg h).trans (improved d).le)]
end

lemma loosen {X K U V : Type} {T : H → X → Y} {S : K → U → V}
    (le : d ≤ r) (h : close_at T S n d) : close_at T S n r :=
by obtain ⟨u,v,p,q,w⟩ := h; exact ⟨u,v,p,q,w.trans le⟩

lemma binary_profiles (e : bool ↪ Y) (h : gap Y d) (le : d ≤ r) (hi : 2/27 ≤ r) :
    profiles (everywhere e) (anchored e ff) r :=
begin
  intros n hn,by_cases a : n=1,
  { subst n,exact loosen le (initial e ff h) },
  refine loosen hi _,
  by_cases b : n=2,
  { subst n,exact ⟨_,_,(binary_second e).1,(binary_second e).2,by rw [abs_of_nonneg (by norm_num : (0:ℝ)≤4/27-1/8)];norm_num⟩ },
  exact binary_later e (by omega)
end

lemma joint_witness (e : bool ↪ Y) (h : gap Y d) :
    augmented (everywhere e) (anchored e ff) (enhanced d) :=
begin
  refine ⟨binary_profiles e h (improved d).le _,binary_square e h⟩,
  unfold enhanced, linarith only [sq_nonneg d]
end

lemma three_profiles (e : fin 3 ↪ Y) (h : gap Y d) :
    profiles (everywhere e) (anchored e 0) d :=
begin
  intros n hn,by_cases a : n=1,
  { subst n,exact initial e 0 h },
  exact coincident (gap_nonneg h) (large_equal e 0 (by omega))
end

end curve
end agnostic
end ds_audit
