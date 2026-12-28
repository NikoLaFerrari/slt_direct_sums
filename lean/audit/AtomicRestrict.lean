/-
Restrict the inputs and targets simultaneously. Keep all labels that
the restricted targets can produce. The embedding forgets only proofs
of membership in finite sets, never observable information.
-/
import .AtomicTransport

noncomputable theory
open_locale big_operators classical filter
open finset filter
namespace ds_audit
namespace atomic

open sample
variables {N I H X Y : Type} {p : X → ℝ} {s : finset X} {c : finset H}

def names (T : H → X → Y) (s : finset X) (c : finset H) : finset Y :=
  (c.product s).image (λ u,T u.1 u.2)

def truncate (T : H → X → Y) (s : finset X) (c : finset H)
    (h : ↥c) (x : ↥s) : ↥(names T s c) :=
  ⟨T h x,mem_image.mpr ⟨(h.val,x.val),mem_product.mpr ⟨h.property,x.property⟩,rfl⟩⟩

def expand (s : finset X) (v : finset Y) (z : obs N ↥s ↥v) : obs N X Y :=
  (λ i,(z.1 i).val,z.2.1.val,λ i,(z.2.2 i).val)

lemma expand_inj (N : Type) (s : finset X) (v : finset Y) :
    function.injective (expand s v : obs N ↥s ↥v → obs N X Y) :=
begin
  rintro ⟨x,t,y⟩ ⟨u,b,w⟩ h,
  have hx := congr_arg prod.fst h, have ht := congr_arg (λ z : obs N X Y,z.2.1) h,
  have hy := congr_arg (λ z : obs N X Y,z.2.2) h,
  have a : x = u := funext (λ i,subtype.val_injective (congr_fun hx i)),
  have e : y = w := funext (λ i,subtype.val_injective (congr_fun hy i)),
  have d : t = b := subtype.val_injective ht, rw [a,e,d]
end

def each {A B : Type} (f : A → B) (x : I → A) : I → B := λ i,f (x i)

lemma each_inj {A B : Type} {f : A → B} (h : function.injective f) (I : Type) :
    function.injective (each f : (I → A) → I → B) :=
begin
  intros x y e, funext i, have d := congr_fun e i, exact h d
end

def one_model (N : Type) [fintype N] (T : H → X → Y) (hp : probability p)
    (hs : 0 < mass p s) (c : finset H) :
    model (task N T) p s (λ h,h ∈ c)
      (experiment (condition p s) (truncate T s c) :
        ↥c → obs N ↥s ↥(names T s c) → ℝ) (test (truncate T s c)) :=
begin
  refine ⟨expand s (names T s c),subtype.val,subtype.val,
    expand_inj _ _ _,subtype.val_injective,λ h hh,⟨⟨h,hh⟩,rfl⟩,hs,
    experiment_law (conditional_law hp hs) _,_⟩,
  intros a k,
  apply finite_window _ _ hp hs a ((task N (truncate T s c)).seen k)
    (one_seen N _ k) _ _ _ _ _ (one_mass _ _ k),
  { exact λ z hz,⟨raw z,one_range _ _ k z hz⟩ },
  { intros, refl },
  { intros, refl }
end

def many_model (N I : Type) [fintype N] [fintype I] (T : H → X → Y)
    (hp : probability p) (hs : 0 < mass p s) (c : finset H) :
    model (tasks N I T) p s (λ h,∀ i,h i ∈ c)
      (independent (experiment (condition p s) (truncate T s c)) :
        (I → ↥c) → (I → obs N ↥s ↥(names T s c)) → ℝ) (answer (test (truncate T s c))) :=
begin
  refine ⟨each (expand s (names T s c)),each subtype.val,each subtype.val,
    each_inj (expand_inj N s (names T s c)) I,each_inj subtype.val_injective I,
    λ h hh,⟨λ i,⟨h i,hh i⟩,rfl⟩,hs,_,_⟩,
  { intro k, exact @law.prod I (obs N ↥s ↥(names T s c)) _ _
      (λ i,experiment (condition p s) (truncate T s c) (k i))
      (λ i,experiment_law (conditional_law hp hs) (truncate T s c) (k i)) },
  intros a k,
  apply finite_window _ _ hp hs a ((tasks N I (truncate T s c)).seen k)
    (many_seen N I _ k) _ _ _ _ _ (many_mass _ _ k),
  { exact λ z hz,⟨λ u,raw (z u.1) u.2,many_range _ _ k z hz⟩ },
  { intros, refl },
  { intros, refl }
end

end atomic
end ds_audit
