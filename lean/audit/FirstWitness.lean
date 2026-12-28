/-
An isolated list produces the lower bound. The law is on the original
observations. Its support is the image of the list.
-/
import .FirstValue

noncomputable theory
open_locale big_operators classical
open finset
namespace ds_audit
namespace one
open uniform

variables {Z J I : Type} [fintype Z] [fintype J] [fintype I]
variables {p : Z → ℝ} {U V : Z → Prop} {R : Z → Z → Prop} {t : ℝ}

variables [nonempty I]

def on_list (row : I → Z) (z : Z) := ∑ i,if row i=z then flat i else 0

lemma evaluate (row : I → Z) (f : Z → ℝ) :
    (∑ z,on_list row z * f z) = ∑ i,flat i * f (row i) :=
begin
  unfold on_list,simp_rw [sum_mul],rw [sum_comm],
  refine sum_congr rfl (λ i _,_),rw [sum_eq_single (row i)],
  { simp },
  { intros z _ e,simp [ne.symm e] },
  { simp }
end

lemma list_law (row : I → Z) : law (on_list row) :=
begin
  refine ⟨λ z,sum_nonneg (λ i _,_),_⟩,
  { split_ifs,exact law_flat.1 i,exact le_rfl },
  have g := evaluate row (λ _,1),simp only [mul_one] at g, exact g.trans law_flat.2
end

lemma attain [nonempty J] (F : Z → J → Prop) (row : I → Z) (sel : I → J)
    (test : ∀ i j,F (row i) (sel j) ↔ i=j) :
    1-1/(fintype.card I:ℝ) ≤ first_value (on_list row) F :=
begin
  have E : ∀ j,mass (on_list row) F (sel j)=flat j,
  { intro j,have e := evaluate row (λ z,if F z (sel j) then 1 else 0),
    have g : mass (on_list row) F (sel j) =
       ∑ z,on_list row z * (if F z (sel j) then 1 else 0),
    { unfold mass,refine sum_congr rfl (λ z _,_),split_ifs;simp },
    rw [g,e,sum_eq_single j],
    { simp [test] }, { intros i _ d,simp [test,d] }, { simp } },
  let v : Z → ℝ := λ z,univ.sup' univ_nonempty (deviation (on_list row) F z),
  change _ ≤ ∑ z,on_list row z * v z,
  rw [evaluate],
  have e : (∑ i : I,flat i * (1-1/(fintype.card I:ℝ))) = 1-1/(fintype.card I:ℝ) :=
    by rw [←sum_mul,law_flat.2,one_mul],
  refine le_trans (le_of_eq e.symm) _,refine sum_le_sum (λ i _,mul_le_mul_of_nonneg_left _ (law_flat.1 _)),
  refine le_trans _ (le_sup' (deviation (on_list row) F (row i)) (mem_univ (sel i))),
  unfold deviation,rw [if_pos ((test i i).2 rfl),E],exact le_abs_self _
end

end one
end ds_audit
