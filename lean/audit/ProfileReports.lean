/-
Observation noise may be chosen adversarially at every sample size. A
single sequence of reported values must be compatible with both classes.
-/
import .ProfileSharp

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace agnostic
namespace curve
open symbol

variables {Y H K X U V : Type} {T : H → X → Y} {S : K → U → V} {ε d : ℝ} {n : ℕ}

def compatible (T : H → X → Y) (n : ℕ) (z ε : ℝ) :=
  ∃ u,value T n u ∧ |z-u| ≤ ε

def common (T : H → X → Y) (S : K → U → V) (n : ℕ) (ε : ℝ) :=
  ∃ z,compatible T n z ε ∧ compatible S n z ε

def reports (T : H → X → Y) (S : K → U → V) (ε : ℝ) :=
  ∃ z : ℕ → ℝ,∀ n : ℕ,1≤n → compatible T n (z n) ε ∧ compatible S n (z n) ε

def hidden (Y : Type) (ε : ℝ) :=
  ∃ (H : Type) (T S : H → bool → Y), function.injective T ∧ function.injective S ∧
    opposite T S ∧ reports T S ε

def hidden_joint (Y : Type) (ε : ℝ) :=
  ∃ T S : bool → bool → Y, function.injective T ∧ function.injective S ∧
    opposite T S ∧ reports T S ε ∧ common (tensor T) (tensor S) 1 ε

lemma midpoint : common T S n ε ↔ close_at T S n (2*ε) :=
begin
  split,
  { rintro ⟨z,⟨u,hu,near⟩,v,hv,near'⟩,
    rw [abs_le] at near near',
    refine ⟨u,v,hu,hv,abs_le.mpr ⟨_,_⟩⟩;linarith },
  { rintro ⟨u,v,hu,hv,near⟩,rw [abs_le] at near,
    exact ⟨(u+v)/2,⟨u,hu,by rw [abs_le];split;linarith⟩,
      v,hv,by rw [abs_le];split;linarith⟩ }
end

lemma common_curve : reports T S ε ↔ profiles T S (2*ε) :=
begin
  split,
  { rintro ⟨z,h⟩ n hn, exact midpoint.mp ⟨z n,h n hn⟩ },
  { intro h,
    have chosen : ∀ n : ℕ, ∃ z,1 ≤ n → compatible T n z ε ∧ compatible S n z ε,
    { intro n,by_cases b : 1≤n,
      { obtain ⟨z,g⟩ := midpoint.mpr (h n b),exact ⟨z,λ _,g⟩ },
      { exact ⟨0,λ e,(b e).elim⟩ } },
    exact classical.axiom_of_choice chosen }
end

lemma hide_marginal (h : marginal_pair Y d) (r : d ≤ 2*ε) : hidden Y ε :=
begin
  obtain ⟨I,A,B,i,j,p,u⟩ := h,
  exact ⟨I,A,B,i,j,p,common_curve.mpr (λ n hn,loosen r (u n hn))⟩
end

lemma hide_joint (h : augmented_pair Y d) (r : d ≤ 2*ε) : hidden_joint Y ε :=
begin
  obtain ⟨A,B,i,j,p,u,v⟩ := h,
  exact ⟨A,B,i,j,p,common_curve.mpr (λ n hn,loosen r (u n hn)),midpoint.mpr (loosen r v)⟩
end

lemma threshold (h : gap Y d) (enough : rich Y) :
    (hidden Y ε ↔ d/2 ≤ ε) ∧ (hidden_joint Y ε ↔ enhanced d/2 ≤ ε) :=
begin
  refine ⟨⟨_,λ r,hide_marginal (attain_marginal h enough) (by linarith only [r])⟩,
    ⟨_,λ r,hide_joint (attain_augmented h enough) (by linarith only [r])⟩⟩,
  { rintro ⟨I,A,B,i,j,p,u⟩,
    haveI : nonempty I := by obtain ⟨x,a,b,d⟩ := p.1; exact ⟨a⟩,
    have a := lower_marginal h p (common_curve.mp u 1 le_rfl),
    linarith only [a] },
  { rintro ⟨A,B,i,j,p,u,v⟩,
    have a := lower_square h p (midpoint.mp v),
    linarith only [a] }
end

end curve
end agnostic
end ds_audit
