/-
Two names keep the higher-sample errors below the square gap. With three
names the marginal values coincide at every sample size starting at two.
-/
import .ProfilePair

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve
open symbol

open sparse
variables {Y : Type} {n : ℕ}

lemma binary_second (e : bool ↪ Y) :
    value (everywhere e) 2 (1/8) ∧ value (anchored e ff) 2 (4/27) :=
begin
  have E := first_two_agree _ _ (distinct_names e) (anchor_names e ff) (name_change e)
    (input_unique e) (not_all (switches e ff)),
  have few : ¬several bool,
  { intro h, have a := h (by apply_instance), norm_num [fintype.card_bool] at a },
  have A := two_value (E.2.1.1 (by apply_instance : fintype bool)),
  have B := two_value ((E.2.2 (switches e ff)).2 few),
  rw [value_eq,at_two,value_eq,at_two],
  exact ⟨by norm_num [alpha,fintype.card_bool] at A;exact A,B⟩
end

lemma binary_later (e : bool ↪ Y) (hn : 3≤n) :
    close_at (everywhere e) (anchored e ff) n (2/27) :=
begin
  haveI : nonempty (fin n) := ⟨⟨0,by omega⟩⟩,
  obtain ⟨u,hu⟩ := sample_price (name_change e) n,
  obtain ⟨v,hv⟩ := sample_price (switches e ff).2.2 n,
  refine ⟨u,v,hu,hv,_⟩,
  rw [value_eq] at hu hv,
  have le : u≤v := inf_case hv (λ w h,hu.1 w (restrict_anchor e ff h)),
  have le' : v - 2/27 ≤ u,
  { refine inf_case hu _, intros w h,
    have g : mode.cap_mode (fin n) bool w :=
      on_names (distinct_names e) (input_unique e tt) h bool _ (by apply_instance)
        (function.embedding.refl bool),
    have f := hv.1 _ (ignore_invalid hn _ (anchor_names e ff) (switches e ff).1 g),
    linarith only [f] },
  rw [abs_of_nonneg (sub_nonneg.mpr le)], linarith only [le']
end

lemma large_equal (e : fin 3 ↪ Y) (b : fin 3) (hn : 2≤n) :
    same_value (everywhere e) (anchored e b) n :=
begin
  have many : several (fin 3),
  { intro g, rw [subsingleton.elim g (by apply_instance : fintype (fin 3)),fintype.card_fin] },
  have size : same_size (fin 3) (fin 3) :=
    or.inl ⟨(by apply_instance),(by apply_instance),rfl⟩,
  rw [same_value_eq],
  by_cases a : n=2,
  { subst n,
    have E := first_two_agree _ _ (distinct_names e) (anchor_names e b) (name_change e)
      (input_unique e) (not_all (switches e b)),
    simp only [agree,at_two],
    exact shared_size E.2.1 ((E.2.2 (switches e b)).1 many) size },
  have h := equal_later (distinct_names e) (anchor_names e b) (name_change e)
    (input_unique e) (switches e b) many many size n (by omega),
  obtain ⟨w,hw⟩ := risk_exists _ (name_change e) n,
  refine ⟨w,hw,_⟩,unfold risk,rw [←h],exact hw
end

end curve
end agnostic
end ds_audit
