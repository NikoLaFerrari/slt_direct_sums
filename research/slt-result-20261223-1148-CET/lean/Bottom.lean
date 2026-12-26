/-
Universal lower bound, including products of nonempty factors without
a constant input. Pinning one position per factor costs at most one.
-/
import .Dependent
noncomputable theory
namespace ds
variables {J : Type} {s : J} {l : list J} {F : J → family} {k : J → ℕ} {m : ℕ}

def many_min (k : J → ℕ) (s : J) (l : list J) :=
  max (k s+1) (total (s::l) k)

structure pinned_cube (F : family) (m : ℕ) :=
(D : Type)
(q : D → F.X)
(R : Type)
(r : R → F.H)
(a : F.X)
(axes : size D m)
(wit : cube (F.trace q r))
(fix : ∀ x y, F.val (r x) a = F.val (r y) a)

lemma pinned.witness {G : family} (h : pinned G m) : nonempty (pinned_cube G m) :=
begin
  cases h with D h, cases h with q h, cases h with R h, cases h with r h,
  cases h with i h, exact ⟨⟨D,q,R,r,i,h.1,h.2.1,h.2.2⟩⟩
end

lemma pinned_sum (h : covers s l) (d : ∀ j, pinned (F j) (k j)) :
  (tensor F).shatters (total (s :: l) k) :=
begin
  let w := λ j, classical.choice (d j).witness,
  let D := Σ j : J,(w j).D, let R := Π j : J,(w j).R,
  let a := λ j,(w j).a,
  let q : D → (tensor F).X := λ x, dput a x.fst ((w x.fst).q x.snd),
  let r : R → (tensor F).H := λ v j,(w j).r (v j),
  refine ⟨D,q,R,r,size_sigma _ ⟨h.2.1,h.1⟩ h.2.2 (λ j,(w j).axes),
    h.enum.finite.pi (λ j,(w j).wit.1),⟨λ j,classical.choice (w j).wit.2.1⟩,_⟩,
  intros u x, cases x with j i, cases (w j).wit.2.2 (u j) i with v hv,
  refine ⟨dput u j v,_,_⟩,
  { intro eq, apply hv.1,
    have e := congr_fun eq j,
    change (F j).val ((w j).r (dput u j v j)) (dput a j ((w j).q i) j) =
           (F j).val ((w j).r (u j)) (dput a j ((w j).q i) j) at e,
    rw [dput_self,dput_self] at e, exact e },
  { intros y ne, cases y with k t, funext b,
    change (F b).val ((w b).r (dput u j v b)) (dput a k ((w k).q t) b) =
           (F b).val ((w b).r (u b)) (dput a k ((w k).q t) b),
    by_cases e : b = j,
    { subst b, rw dput_self, by_cases eq : k = j,
      { subst k, rw dput_self, exact hv.2 _ (λ e,ne (by subst t; refl)) },
      { rw dput_ne _ _ (λ h : j = k,eq h.symm), exact (w j).fix _ _ } },
    { rw dput_ne _ _ e } }
end

lemma one_in_tensor (d : ∀ j,(F j).inhabited) (c : (F s).shatters m) :
  (tensor F).shatters m :=
begin
  cases c with D h, cases h with q h, cases h with R h, cases h with r h,
  let a := λ j,classical.choice (d j).1, let b := λ j,classical.choice (d j).2,
  refine ⟨D,λ i,dput a s (q i),R,λ x,dput b s (r x),h.1,h.2.1,h.2.2.1,_⟩,
  intros x i, cases h.2.2.2 x i with y hy,
  refine ⟨y,_,_⟩,
  { intro e, apply hy.1, have t := congr_fun e s,
    change (F s).val (dput b s (r y) s) (dput a s (q i) s) =
      (F s).val (dput b s (r x) s) (dput a s (q i) s) at t,
    rw [dput_self,dput_self,dput_self] at t, exact t },
  { intros k ne, funext j,
    change (F j).val (dput b s (r y) j) (dput a s (q k) j) =
      (F j).val (dput b s (r x) j) (dput a s (q k) j),
    by_cases e : j = s,
    { subst j, rw [dput_self,dput_self,dput_self], exact hy.2 k ne },
    { rw [dput_ne _ _ e,dput_ne b _ e] } }
end

lemma lower_from_pin {t : J → ℕ} (h : covers s l)
  (d : ∀ j,(F j).shatters (k j+1)) (p : ∀ j,pinned (F j) (t j)) :
  (tensor F).shatters (max (k s+1) (total (s::l) t)) :=
begin
  cases le_total (k s+1) (total (s::l) t) with small big,
  { rw max_eq_right small, exact pinned_sum h p },
  { rw max_eq_left big, exact one_in_tensor (λ j,positive_family (d j)) (d s) }
end

theorem many_lower (h : covers s l) (d : ∀ j,(F j).shatters (k j+1)) :
  (tensor F).shatters (many_min k s l) :=
  lower_from_pin h d (λ j,pin (d j))

end ds
