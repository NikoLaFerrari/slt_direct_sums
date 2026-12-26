/-
Main compression product theorem. A task may specify arbitrary admissible
samples closed under taking subsamples, reordering and repetition. For a
partial class use records X × Y, input proj₁ and the sample predicate
"realizable" below. The product asks for the two realizations independently.
-/
import .ListProducts
noncomputable theory
namespace ds

namespace records
variables {A X : Type}

def realizable {H : Type} (predicts : H → A → Prop) (s : list A) :=
  ∃ h,∀ a ∈ s,predicts h a

lemma realizable_sub {H : Type} (predicts : H → A → Prop) :
  hereditary (realizable predicts) :=
begin
  intros s t hs ht,cases hs with h e,exact ⟨h,λ a ha,e a (ht a ha)⟩
end

end records

open records

theorem compression_products :
  (∀ (A X : Type) (f : A → X) (F : list A → Prop) (w : ℕ),
      bounded f F w → per_cap f F w) ∧
  ∀ (A B X Y : Type) (f : A → X) (g : B → Y) (F : list A → Prop) (G : list B → Prop),
    hereditary F → hereditary G →
    (∀ a b n m d w : ℕ,
      ¬compress f (restrict F n) d a → ¬compress g (restrict G m) d b →
      compress (joint f g) (restrict (independent F G) (n*m)) d w → a.succ*b.succ ≤ w) ∧
    (∀ a b w : ℕ, ¬bounded f F a → ¬per_cap g G b →
      bounded (joint f g) (independent F G) w → a.succ*b.succ ≤ w) ∧
    (∀ a b w : ℕ, ¬per_cap f F a → ¬per_cap g G b →
      per_cap (joint f g) (independent F G) w → a.succ*b.succ ≤ w) ∧
    (∀ a b h k : ℕ,
      least (bounded f F) a.succ → least (bounded g G) b.succ →
      least (per_cap f F) h.succ → least (per_cap g G) k.succ →
      least (per_cap (joint f g) (independent F G)) (h.succ*k.succ) ∧
      bounded (joint f g) (independent F G) (a.succ*b.succ) ∧
      ∀ w,bounded (joint f g) (independent F G) w →
           (a.succ*k.succ ≤ w ∧ h.succ*b.succ ≤ w)) :=
begin
  refine ⟨λ A X f F w,full_caps,_⟩,
  intros A B X Y f g F G l r,
  refine ⟨λ a b n m d w u v z,cap_bound l r z u v,
          λ a b w u v z,mixed_lower l r u v z,
          λ a b w u v z,capped_lower l r u v z,_⟩,
  intros a b h k fa gb fh gk,
  refine ⟨exact_caps l r fh gk,bounded_upper fa.1 gb.1,_⟩,
  intros w j,
  refine ⟨mixed_lower l r (forbid fa) (forbid gk) j,_⟩,
  rw nat.mul_comm,exact mixed_lower r l (forbid gb) (forbid fh) (reverse_order j)
end

end ds
