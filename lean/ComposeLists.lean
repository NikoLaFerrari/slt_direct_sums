/-
Combining two compression schemes uses whole product records.
The projections of an arbitrary sample need not form a full grid.
-/
import .Transfer
noncomputable theory
namespace ds
namespace records
open extend
variables {A B X Y : Type} {a b d e w : ℕ} {f : A → X} {g : B → Y}
variables {R : list A → Prop} {T : list B → Prop} {U : list (A × B) → Prop}

lemma lifted {s : list A} {t : list B} {h : B → A} (sub : part s (t.map h)) :
  ∃ l,part l t ∧ l.map h = s :=
begin
  induction s with a s ih,
  { exact ⟨[],λ _ ha,false.elim ha,rfl⟩ },
  { cases from_map (sub a (or.inl rfl)) with b hb,
    cases ih (λ u hu,sub u (or.inr hu)) with l hl,
    refine ⟨b :: l,_,_⟩,
    { intros v hv, cases hv with e e,{subst v,exact hb.1},{exact hl.1 _ e} },
    { rw [list.map_cons,hb.2,hl.2] } }
end

lemma name_length {i d : ℕ} (h : i ≤ d) : i ∈ labels (d+1) :=
begin
  induction d with d ih generalizing i,
  { have : i = 0 := nat.le_antisymm h (nat.zero_le _),subst i,exact or.inl rfl },
  { cases i with i,
    { exact or.inl rfl },
    { exact or.inr (memmap nat.succ (ih (nat.le_of_succ_le_succ h))) } }
end

lemma recover (l t : list A) :
  list.take l.length (l ++ t) = l ∧ list.drop l.length (l ++ t) = t :=
begin
  induction l with a l ih,
  { exact ⟨rfl,rfl⟩ },
  { change a :: list.take l.length (l ++ t) = a :: l ∧ list.drop l.length (l ++ t) = t,
    rw [ih.1,ih.2], exact ⟨rfl,rfl⟩ }
end

lemma combine (L : compress f R d a) (M : compress g T e b)
  (h : ∀ s,U s → R (s.map prod.fst) ∧ T (s.map prod.snd)) :
  compress (joint f g) U (d+e) (a*b) :=
begin
  cases L with S L, cases L with C L, cases L with D L,
  cases M with V M, cases M with P M, cases M with Q M,
  let N := grid (grid C P) (labels (d+1)),
  let G := λ (u : (S × V) × ℕ) (l : list (A × B)) (z : A × B),
      D u.1.1 ((l.take u.2).map prod.fst) z.1 ∧ Q u.1.2 ((l.drop u.2).map prod.snd) z.2,
  refine ⟨_,N,G,_,_⟩,
  { intros u hu l, have m := points (points hu).1,
    exact (L.1 _ m.1 _).prod (M.1 _ m.2 _) },
  intros s hs,
  cases L.2 _ (h s hs).1 with c hc, cases hc with r hr,
  cases M.2 _ (h s hs).2 with p hp, cases hp with v hv,
  cases lifted hr.2.2.1 with l hl, cases lifted hv.2.2.1 with t ht,
  have len : l.length ≤ d := by have hi := hr.2.1;rw [←hl.2,list.length_map] at hi;exact hi,
  have lent : t.length ≤ e := by have hi := hv.2.1;rw [←ht.2,list.length_map] at hi;exact hi,
  refine ⟨((c,p),l.length),l ++ t,inside (inside hr.1 hv.1) (name_length len),_,_,_⟩,
  { rw list.length_append,exact nat.add_le_add len lent },
  { intros z hz,rw list.mem_append at hz,cases hz with h h,
    {exact hl.1 _ h},{exact ht.1 _ h} },
  { intros z hz,
    change D c (((l++t).take l.length).map prod.fst) z.1 ∧
           Q p (((l++t).drop l.length).map prod.snd) z.2,
    rw [(recover l t).1,(recover l t).2,hl.2,ht.2],
    exact ⟨hr.2.2.2 _ (memmap _ hz),hv.2.2.2 _ (memmap _ hz)⟩ }
end
end records
end ds
