/-
Monotonicity of compression width for subproducts. Extend samples by
fixed records at omitted positions. No new information is retained.
-/
import .WordBounds
noncomputable theory
namespace ds
namespace profile
open records records.filters
local attribute [instance] classical.prop_decidable

lemma embeds {A B X Y : Type} {f : A → X} {g : B → Y}
  {T : list A → Prop} {R : list B → Prop} {w : ℕ} (e : A → B) (k : X → Y)
  (inj : function.injective e) (input : ∀ a,g (e a) = k (f a))
  (sample : ∀ s,T s → R (s.map e)) (h : bounded g R w) :
  bounded f T w :=
begin
  cases h with d h,cases h with S h,cases h with C h,cases h with D h,
  let N := λ (c : S) (m : list A) (a : A),D c (m.map e) (e a),
  refine ⟨d,S,C,N,_,_⟩,
  { intros c hc m x l sl all, rw ←list.length_map e l,
    apply h.1 _ hc _ (k x) _ (sl.map inj),intros b hb,cases from_map hb with a ha,
    rw ←ha.2,exact ⟨(input a).trans (congr_arg k (all a ha.1).1),(all a ha.1).2⟩ },
  { intros s hs,cases h.2 _ (sample s hs) with c hc,cases hc with m hm,
    cases lifted hm.2.2.1 with t ht,
    have len := hm.2.1,rw [←ht.2,list.length_map] at len,
    refine ⟨c,t,hm.1,len,ht.1,_⟩,intros a ha,
    change D c (t.map e) (e a),rw ht.2,exact hm.2.2.2 _ (memmap e ha) }
end

variables {I : Type} {A X : I → Type} {P Q : I → Prop} {w n : ℕ}
          {T : Π i,list (A i) → Prop} {f : Π i,A i → X i}
          {b : (I → Prop) → ℕ}

def base (T : Π i,list (A i) → Prop) (z : Π i,A i) :=
  ∀ i s,(∀ a ∈ s,a = z i) → T i s

def fill (z : Π i,A i) (P Q : I → Prop) (a : subtuple A P) : subtuple A Q :=
  λ j,if h : P j.val then a ⟨j.val,h⟩ else z j.val

lemma fill_injective (z : Π i,A i) (sub : ∀ i,P i → Q i) :
  function.injective (fill z P Q) :=
begin
  intros a b eq,funext j,have e := congr_fun eq ⟨j.val,sub _ j.property⟩,
  dsimp only [fill] at e,
  rw [dif_pos j.property,dif_pos j.property] at e,cases j,exact e
end

lemma fill_inputs (z : Π i,A i) (a : subtuple A P) :
  subquery f Q (fill z P Q a) = fill (query f z) P Q (subquery f P a) :=
begin
  funext j,dsimp only [subquery,fill,query],
  by_cases h : P j.val,
  { rw [dif_pos h,dif_pos h] }, { rw [dif_neg h,dif_neg h] }
end

lemma fill_samples {z : Π i,A i} (v : base T z)
  (s : list (subtuple A P)) (h : subtask T P s) :
  subtask T Q (s.map (fill z P Q)) :=
begin
  intro j, rw list.map_map,by_cases hj : P j.val,
  { have eq : ((λ a : subtuple A Q,a j) ∘ fill z P Q) =
       (λ a : subtuple A P,a ⟨j.val,hj⟩),
    { funext a,exact dif_pos hj },
    rw eq,exact h ⟨j.val,hj⟩ },
  { apply v,intros u hu,cases from_map hu with a ha,rw ←ha.2,exact dif_neg hj }
end

theorem monotone {z : Π i,A i} (v : base T z) (sub : ∀ i,P i → Q i)
  (h : bounded (subquery f Q) (subtask T Q) w) :
  bounded (subquery f P) (subtask T P) w :=
  embeds (fill z P Q) (fill (query f z) P Q) (fill_injective z sub)
    (fill_inputs z) (fill_samples v) h

def pad (z : Π i,A i) (P : I → Prop) (a : subtuple A P) (i : I) : A i :=
  if h : P i then a ⟨i,h⟩ else z i

lemma padded_at (z : Π i,A i) (a : subtuple A P) (i : {j // P j}) :
  pad z P a i.val = a i :=
begin
  cases i with j hj,exact dif_pos hj
end

lemma padded_cells {z : Π i,A i} (v : base T z) (P : I → Prop) (fin : listed I)
  (upper : ∀ Q,bounded (subquery f Q) (subtask T Q) (b Q))
  (no : ¬bounded (subquery f P) (subtask T P) w) :
  ∃ l : list (Π i,A i),simple l ∧ l.length = w+1 ∧ limited b l ∧
     ∀ a : Π i,A i,a ∈ l → ∀ i,¬P i → a i = z i :=
begin
  have large := @simultaneous _ _ _ (subtask T P) w (subquery f P)
    (subtuple A) (subtuple X) (finite_subsets fin) (fill z P) (subquery f)
    (fill (query f z) P) (subtask T) b
    (λ Q a,fill_inputs z a) (λ Q s,fill_samples v s) upper no,
  cases large with l hl,
  refine ⟨l.map (pad z P),hl.1.map _,(list.length_map _ _).trans hl.2.1,_,_⟩,
  { intros a d e, funext i, exact (padded_at z a i).symm.trans
      ((congr_fun e i.val).trans (padded_at z d i)) },
  { intro Q, cases hl.2.2 Q with t ht,refine ⟨t,ht.1,_⟩,intros a ha,
    cases from_map ha with u hu,rw ←hu.2,exact ht.2 u hu.1 },
  { intros a ha i hi,cases from_map ha with u hu,rw ←hu.2,exact dif_neg hi }
end

def padded (P : I → Prop) (L : list (I → ℕ)) :=
  ∀ u v : I → ℕ,u ∈ L → v ∈ L → ∀ i,¬P i → u i = v i

theorem on_subset {z : Π i,A i} (v : base T z) (P : I → Prop) (fin : listed I)
  (upper : ∀ Q,bounded (subquery f Q) (subtask T Q) (b Q))
  (no : ¬bounded (subquery f P) (subtask T P) w) :
  ∃ L,witness b (w+1) L ∧ padded P L :=
begin
  cases padded_cells v P fin upper no with l h,
  have fin' : limited b l := h.2.2.1,
  cases classical.axiom_of_choice (one_alphabet fin') with c hc,
  refine ⟨l.map (names c),⟨h.1.map_on _,(list.length_map _ _).trans h.2.1,_,_⟩,_⟩,
  { intros a ha d hd e,funext i,exact (hc i).2 a d ha hd (congr_fun e i) },
  { intros u hu i,cases from_map hu with a ha,rw ←ha.2,exact (hc i).1 a ha.1 },
  { intro Q,cases fin' Q with t ht,
    refine ⟨t.map (names_on c Q),by rw list.length_map;exact ht.1,_⟩,
    intros u hu,cases from_map hu with a ha,rw [←ha.2,←names_mask],
    exact memmap _ (ht.2 a ha.1) },
  { intros u t hu ht i hi,cases from_map hu with a ha,cases from_map ht with d hd,
    rw [←ha.2,←hd.2],exact congr_arg (c i)
      ((h.2.2.2 a ha.1 i hi).trans (h.2.2.2 d hd.1 i hi).symm) }
end

lemma positive {z : Π i,A i} (v : base T z)
  (h : bounded (subquery f P) (subtask T P) w) : 1 ≤ w :=
begin
  let a := @take_on I A P z, have ok : subtask T P [a],
  { intro j, apply v, intros u hu,cases from_map hu with c hc,
    cases hc.1 with e e,
    { rw [←hc.2,e],refl },
    { cases e } },
  cases h with d h,cases h with S h,cases h with C h,cases h with D h,
  cases h.2 [a] ok with c hc,cases hc with m hm,
  refine h.1 _ hm.1 m (subquery f P a) [a] ⟨λ e,false.elim e,trivial⟩ _,
  intros u hu,cases hu with e e,
  { subst u,exact ⟨rfl,hm.2.2.2 a (or.inl rfl)⟩ },
  { cases e }
end

lemma empty_product (T : Π i,list (A i) → Prop) (f : Π i,A i → X i) :
  bounded (subquery f (λ _,false)) (subtask T (λ _,false)) 1 :=
begin
  let P := λ _ : I,false,
  let D := λ (_ : unit) (_ : list (subtuple A P)) (_ : subtuple A P),true,
  refine ⟨0,unit,[()],D,_,λ s hs,⟨(),[],or.inl rfl,nat.le_refl _,λ _ h,false.elim h,λ _ _,trivial⟩⟩,
  intros c hc m x l sl all, cases l with a l,
  { exact nat.zero_le _ },cases l with d l,
  { exact nat.le_refl _ },
  have eq : a = d := funext (λ j,false.elim j.property),
  rw simple at sl,exact false.elim (sl.1 (or.inl eq))
end

end profile
end ds
