/-
A finite observation z includes everything in one column except a conditionally
uniform order index. Its law may depend on the target. For a fixed target h,
the correct label f h z depends on z, never on this order index.
-/
import .Rounding

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit

variables {I Z Y H : Type} [fintype I] [fintype Z] [fintype Y]

lemma separate (g : I → Z → ℝ) :
  (∑ z : I → Z, ∏ i, g i (z i)) = ∏ i, ∑ u, g i u :=
begin
  have E : (∏ i, ∑ u, g i u) =
    ∑ z in fintype.pi_finset (λ i : I, (univ : finset Z)), ∏ i, g i (z i) :=
    finset.prod_univ_sum,
  simpa only [fintype.pi_finset_univ] using E.symm
end

lemma separate_mul (a b : I → Z → ℝ) :
  (∑ z : I → Z, (∏ i, a i (z i)) * ∏ i, b i (z i)) =
    ∏ i, ∑ u, a i u * b i u :=
by simpa only [finset.prod_mul_distrib] using separate (λ i u, a i u * b i u)

lemma law.prod {q : I → Z → ℝ} (h : ∀ i, law (q i)) :
  law (λ z : I → Z, ∏ i, q i (z i)) :=
begin
  refine ⟨λ z, finset.prod_nonneg (λ i _, (h i).1 _), _⟩,
  rw [separate q],
  exact prod_eq_one (λ i _, (h i).2)
end

lemma pow_le_prod {a : I → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, b ≤ a i) :
  b ^ fintype.card I ≤ ∏ i, a i :=
begin
  have o : (∏ i : I, b) ≤ ∏ i, a i :=
    finset.prod_le_prod (λ i _, hb) (λ i _, h i),
  simpa only [prod_const,card_univ] using o
end

lemma succ_gap {k e : ℝ} (hk : 0 ≤ k) (hK : k ≤ 1) (he : 0 ≤ e) (hE : e ≤ 1)
  (r : ℕ) :
  k ^ (r+1) - max (k-e) 0 ^ (r+1) ≤ k ^ r * (1-(1-e) ^ (r+1)) :=
begin
  let b := max (k-e) 0,
  have hb : 0 ≤ b := le_max_right _ _,
  have hb₁ : k-e ≤ b := le_max_left _ _,
  have hb₂ : b ≤ k*(1-e) :=
    max_le (by nlinarith [mul_nonneg he (sub_nonneg.mpr hK)])
      (mul_nonneg hk (sub_nonneg.mpr hE)),
  change k ^ (r+1) - b ^ (r+1) ≤ _,
  induction r with n ih,
  { simp only [zero_add, pow_one, pow_zero, one_mul], linarith },
  { have h : b^(n+1)*(k-b) ≤ (k*(1-e))^(n+1)*e :=
      (mul_le_mul_of_nonneg_left (show k-b ≤ e, by linarith)
        (pow_nonneg hb (n+1))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_left hb hb₂ (n+1)) he),
    rw [mul_pow] at h,
    have hi := mul_le_mul_of_nonneg_left ih hk,
    rw [nat.succ_eq_add_one, pow_succ k (n+1), pow_succ b (n+1), pow_succ (1-e) (n+1)],
    rw [pow_succ k n] at *,
    nlinarith only [hi,h] }
end

def independent (w : H → Z → ℝ) (h : I → H) (z : I → Z) : ℝ :=
  ∏ i, w (h i) (z i)

def answer (f : H → Z → Y) (h : I → H) (z : I → Z) : I → Y :=
  λ i, f (h i) (z i)

def count_orders (K : Z → ℕ) (z : I → Z) := ∏ i, K (z i)

def decoder (I Y : Type) [fintype I] (K : Z → ℕ) :=
  Π z : I → Z, fin (count_orders K z) → (I → Y)

def success (w : H → Z → ℝ) (f : H → Z → Y) (Q : (I → Z) → (I → Y) → ℝ)
  (h : I → H) : ℝ :=
  ∑ z, independent w h z * Q z (answer f h z)

lemma count_pos {K : Z → ℕ} (hK : ∀ x, 0 < K x) (z : I → Z) :
  0 < count_orders K z := prod_pos (λ i _, hK (z i))

lemma divided_score (p : Z → ℝ) (s : Z → ℝ) (K : Z → ℕ)
  (hp : law p) (hs : ∀ z, 0 ≤ s z) (hu : ∀ z, s z ≤ 1) (hK : ∀ z, 0 < K z)
  {e κ : ℝ} (he : 1-e ≤ ∑ z, p z * s z) (hκ : ∑ z, p z/(K z : ℝ) = κ) :
  max (κ-e) 0 ≤ ∑ z, p z/(K z : ℝ) * s z :=
begin
  refine max_le _ (sum_nonneg (λ z _, mul_nonneg
    (div_nonneg (hp.1 z) (nat.cast_nonneg _)) (hs z))),
  have inequality : ∑ z, (p z/(K z : ℝ) - p z/(K z : ℝ)*s z) ≤
    ∑ z, (p z - p z*s z),
  { refine sum_le_sum (λ z _, _),
    have hk : (1:ℝ) ≤ K z := by exact_mod_cast (show 1 ≤ K z, from hK z),
    have hh := div_le_self (hp.1 z) hk,
    simpa only [mul_sub, mul_one] using mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (hu z)) },
  rw [sum_sub_distrib, sum_sub_distrib,hκ,hp.2] at inequality,
  linarith
end

/-- Single-column feasibility implies one simultaneous decoder. The score is
    the conditional frequency of giving the correct *whole* output vector.
    No independence is assumed between conditional loss and order count. -/
theorem order_decoder (I : Type) [fintype I] {w : H → Z → ℝ} {p : Z → Y → ℝ}
  {f : H → Z → Y} {K : Z → ℕ} {e κ : ℝ}
  (hw : ∀ h, law (w h)) (hp : ∀ z, law (p z)) (hk : ∀ z, 0 < K z)
  (hE : e ≤ 1) (hκ : ∀ h, ∑ z, w h z/(K z : ℝ) = κ)
  (hs : ∀ h, 1-e ≤ ∑ z, w h z * p z (f h z)) :
  ∃ A : decoder I Y K, ∀ h : I → H,
    (1-e)^fintype.card I - (κ^fintype.card I - max (κ-e) 0^fintype.card I)
      ≤ success w f (λ z, guess (A z)) h :=
begin
  let P : (I → Z) → (I → Y) → ℝ := λ z y, ∏ i, p (z i) (y i),
  have hP : ∀ z, law (P z) := λ z, law.prod (λ i, hp (z i)),
  choose A hA using (λ z : I → Z, round_guess (hP z) (count_pos hk z)),
  refine ⟨A, λ h, _⟩,
  let W := independent w h,
  let L : (I → Z) → ℝ := λ z, P z (answer f h z),
  let D : (I → Z) → ℝ := λ z, W z / (count_orders K z : ℝ),
  have hW : law W := law.prod (λ i, hw (h i)),
  have first : (1-e)^fintype.card I ≤ ∑ z, W z * L z,
  { have t := separate_mul (λ i x, w (h i) x) (λ i x, p x (f (h i) x)),
    exact (pow_le_prod (sub_nonneg.mpr hE) (λ i, hs (h i))).trans_eq t.symm },
  have dprod : ∀ z : I → Z, D z = ∏ i, w (h i) (z i)/(K (z i) : ℝ),
  { intro z, simp only [D,W,independent,count_orders,nat.cast_prod,prod_div_distrib] },
  have divsum : ∑ z, D z = κ^fintype.card I,
  { simp_rw [dprod],
    rw [separate (λ i x, w (h i) x/(K x : ℝ))],
    simp only [hκ,prod_const,card_univ] },
  have second : max (κ-e) 0^fintype.card I ≤ ∑ z, D z * L z,
  { simp_rw [dprod],
    have t := separate_mul (λ i x, w (h i) x/(K x : ℝ)) (λ i x, p x (f (h i) x)),
    refine le_trans _ (le_of_eq t.symm),
    refine pow_le_prod (le_max_right _ _) (λ i, _),
    exact divided_score (w (h i)) (λ x, p x (f (h i) x)) K (hw (h i))
      (λ x, (hp x).1 _) (λ x, (hp x).le_one _) hk (hs (h i)) (hκ (h i)) },
  have hit : ∑ z, (W z * L z - (D z - D z * L z)) ≤ success w f (λ z, guess (A z)) h,
  { refine sum_le_sum (λ z _, _),
    refine le_trans _ (mul_le_mul_of_nonneg_left (hA z (answer f h z)) (hW.1 z)),
    change W z * L z - (D z - D z * L z) ≤
      W z * (L z - (1 - L z) / (count_orders K z : ℝ)),
    dsimp only [D], simp only [div_eq_mul_inv], exact le_of_eq (by ring) },
  rw [sum_sub_distrib, sum_sub_distrib, divsum] at hit,
  linarith
end

end ds_audit
