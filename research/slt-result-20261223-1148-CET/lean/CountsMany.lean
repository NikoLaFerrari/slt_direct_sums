/-
Each joint position must have a factor in which the queried input is
unique there and the associated output can vary.
-/
import .Bottom
noncomputable theory
namespace ds
local attribute [instance] classical.prop_decidable
variables {D J R : Type} {s : J} {l : list J} {F : J → family} {k t : J → ℕ} {m : ℕ}

lemma useful_factor {q : D → (tensor F).X} {r : R → (tensor F).H}
  (c : cube ((tensor F).trace q r)) (i : D) : ∃ j,useful (F j) (λ x,q x j) i :=
begin
  let x := classical.choice c.2.1, cases c.2.2 x i with y hy,
  have diff : ∃ j,(F j).val (r y j) (q i j) ≠ (F j).val (r x j) (q i j),
  { by_contra no, apply hy.1, funext j, by_contra e, exact no ⟨j,e⟩ },
  cases diff with j hj, refine ⟨j,_,r y j,r x j,hj⟩,
  intros b hb, by_contra ne, apply hj, change q b j = q i j at hb,
  rw ←hb, have t := congr_fun (hy.2 _ ne) j, exact t
end

lemma count_many (h : covers s l) {q : D → (tensor F).X} {r : R → (tensor F).H}
  (c : cube ((tensor F).trace q r)) (d : size D m)
  (u : ∀ j n,size {x : D // useful (F j) (λ i,q i j) x} n → n ≤ t j) :
  m ≤ total (s :: l) t :=
begin
  let G := λ j, {x : D // useful (F j) (λ i,q i j) x},
  have e : ∀ j,∃ n,size (G j) n := λ j,(d.finite.sub _).size,
  let f := λ j,classical.some (e j),
  have sz : ∀ j,size (G j) (f j) := λ j,classical.some_spec (e j),
  let v : D → sigma G := λ i, ⟨classical.some (useful_factor c i),
    ⟨i,classical.some_spec (useful_factor c i)⟩⟩,
  have g : function.injective v := λ i j eq,congr_arg (λ x : sigma G,x.snd.val) eq,
  exact nat.le_trans (d.le (size_sigma G (show simple (s::l),from ⟨h.2.1,h.1⟩) h.2.2 sz) v g)
    (total_le (λ j _,u j _ (sz j)))
end

def limited (G : family) (k t : ℕ) :=
  G.finite ∧ G.dim (k+1) ∧ pinned G t ∧
  ∀ (D : Type) (m : ℕ), size D m → k+1 < m → ∀ (q : D → G.X) (n : ℕ),
      size {x : D // useful G q x} n → n ≤ t

lemma choose_bits (n v : ℕ) (u : v ≤ 1) : ∃ G, limited G n (n+v) :=
begin
  cases any_size (n+1) with A sa,
  cases v with v,
  { have d := bits_dim sa,
    exact ⟨bits A,bits_fin sa,d,pin d.1,λ D m h g q t,repeated sa h g q⟩ },
  { have e : v = 0 := nat.eq_zero_of_le_zero (nat.le_of_succ_le_succ u), subst v,
    have d := blank_dim sa,
    exact ⟨with_blank A,blank_fin sa,d,use_anchor (has_blank A) d.1,
      λ D m h g q t,blank_bound sa q⟩ }
end

theorem small_many (h : covers s l) (d : ∀ j,k j ≤ k s) (b : ∀ j, t j ≤ 1) :
  attained k (max (k s+1) (total (s::l) (λ j,k j + t j))) :=
begin
  let F := λ j,classical.some (choose_bits (k j) (t j) (b j)),
  have w : ∀ j, limited (F j) (k j) (k j + t j) :=
    λ j,classical.some_spec (choose_bits (k j) (t j) (b j)),
  have v := λ j,(w j).2.1,
  refine ⟨F,λ j,⟨(w j).1,positive_family (v j).1,v j⟩,
    lower_from_pin h (λ j,(v j).1) (λ j,(w j).2.2.1),_⟩,
  intros m c, cases c with D c, cases c with q c, cases c with R c, cases c with r c,
  cases le_or_gt m (k s+1) with low high,
  { exact le_trans low (le_max_left _ _) },
  { apply nat.le_trans _ (le_max_right _ _),
    exact count_many h c.2 c.1
      (λ j n, (w j).2.2.2 D m c.1 (lt_of_le_of_lt (nat.succ_le_succ (d j)) high) _ n) }
end

end ds
