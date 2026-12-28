/-
The number of distinct permutations depends only on the equality pattern.
The reciprocal expectation in the discrete experiment is the limit of the
finite ones, including ties and zero masses.
-/
import .AtomicWord
import data.fintype.perm

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

variables {N X : Type} [fintype N] {p : X → ℝ} {s : finset X}

def orbit (x : N → X) : finset (N → X) :=
  univ.image (λ σ : equiv.perm N,x ∘ σ)

def orders (x : N → X) := (orbit x).card

lemma orbit_iff (x y : N → X) :
    y ∈ orbit x ↔ ∃ σ : equiv.perm N,x ∘ σ = y :=
by simp [orbit]

lemma one_orders (x : N → X) : 1 ≤ (orders x : ℝ) :=
begin
  have E : 0 < orders x := card_pos.mpr
    ⟨x,(orbit_iff _ _).mpr ⟨equiv.refl N,rfl⟩⟩,
  exact_mod_cast nat.succ_le_of_lt E
end

lemma finite_orders [fintype X] (x : N → X) : orders x = sample.orders x :=
begin
  let e : ↥(orbit x) ≃ {y : N → X // ∃ σ : equiv.perm N,x ∘ σ = y} :=
  { to_fun := λ u,⟨u.val,(orbit_iff x _).mp u.property⟩,
    inv_fun := λ u,⟨u.val,(orbit_iff x _).mpr u.property⟩,
    left_inv := λ _,subtype.ext rfl, right_inv := λ _,subtype.ext rfl },
  change (orbit x).card = _, rw [← fintype.card_coe (orbit x)],
  unfold sample.orders, exact fibers.card_with _ _ e
end

lemma restricted_orders (x : N → ↥s) :
    orders (λ j,(x j).val) = sample.orders x :=
begin
  let f : (N → ↥s) → N → X := λ x i,(x i).val,
  have hf : function.injective f,
  { intros u v h, funext i, have d := congr_fun h i, exact subtype.val_injective d },
  have E : orbit (f x) = (orbit x).image f,
  { unfold orbit, rw [image_image] },
  rw [← finite_orders,orders,orders],
  change (orbit (f x)).card = _,
  rw [E, card_image_of_injective _ hf]
end

def kappa (N : Type) [fintype N] (p : X → ℝ) :=
  ∑' x : N → X,weight p x / (orders x : ℝ)

lemma total_kappa (N : Type) [fintype N] (hp : probability p) :
    has_sum (λ x : N → X,weight p x / (orders x : ℝ)) (kappa N p) :=
begin
  have h : ∀ x : N → X,0 ≤ weight p x / (orders x : ℝ) :=
    λ x,div_nonneg (nn_weight hp _) (zero_le_one.trans (one_orders x)),
  have e : ∀ u : finset (N → X), ∑ x in u,weight p x / (orders x : ℝ) ≤ 1,
  { intro u, refine le_trans (sum_le_sum (λ x _, _)) (prob_cap (word_prob hp N) u),
    exact div_le_self (nn_weight hp _) (one_orders x) },
  obtain ⟨b,hb,_⟩ := cap_sum h e,
  exact hb.summable.has_sum
end

lemma partial_kappa (N : Type) [fintype N] (hs : 0 < mass p s) :
    (∑ x in box N s,weight p x / (orders x : ℝ)) =
    mass p s ^ fintype.card N * sample.kappa N (condition p s) :=
begin
  rw [box_sum,sample.kappa,mul_sum], refine sum_congr rfl (λ x _,_),
  rw [normalize p hs x,restricted_orders x,mul_div_assoc], refl
end

lemma limit_kappa (N : Type) [fintype N] (hp : probability p) :
    tendsto (λ s,mass p s ^ fintype.card N * sample.kappa N (condition p s))
      at_top (nhds (kappa N p)) :=
begin
  have h := total_kappa N hp, unfold has_sum at h,
  have T : tendsto (mass p) at_top (nhds 1) := hp.2,
  refine (h.comp (cofinal_boxes N X)).congr' _,
  exact (T.eventually (lt_mem_nhds zero_lt_one)).mono (λ i hi,partial_kappa N hi)
end

end atomic
end ds_audit
