/-
Q3, necessary half of the 2/7 classification in Agnostic Boundary.
A hidden concept is T h, so distinct indices may name the same function.
All restrictions are obtained from the empirical-law hypothesis below.
-/
import .AgnosticFork

noncomputable theory
open_locale classical
namespace ds_audit
namespace agnostic

variables {X Y H : Type} {T : H → X → Y} {L : X × Y → X → Y}
variables {x y : X} {a b c d : Y}

def represented (T : H → X → Y) (x y : X) (a b : Y) :=
  ∃ h, T h x = a ∧ T h y = b

def square (T : H → X → Y) (x y : X) : Prop :=
  ∀ i j, represented T x y (T i x) (T j y)

def path (T : H → X → Y) (x y : X) : Prop :=
  ∃ a c b d, letters T x a c ∧ letters T y b d ∧
    represented T x y a b ∧ represented T x y a d ∧
    represented T x y c b ∧ ¬ represented T x y c d

def identifying (T : H → X → Y) (x : X) :=
  ∀ i j, T i x = T j x → T i = T j

lemma covered (hl : below T L) (hx : changes T x) (hy : changes T y)
  (diff : different T x y) (z : X) (hz : changes T z) :
  same_part T x z ∨ same_part T y z :=
begin
  rw [same_iff,same_iff],
  by_contra v,
  have px : different T x z := by_contradiction (λ u,v (or.inl u)),
  have py : different T y z := by_contradiction (λ u,v (or.inr u)),
  obtain ⟨_,_,_,_,p⟩ := different_cycle hl hx hy diff,
  obtain ⟨_,_,_,_,q⟩ := different_cycle hl hx hz px,
  obtain ⟨_,_,_,_,r⟩ := different_cycle hl hy hz py,
  obtain ⟨i,_,_⟩ := hx,
  exact triangle hl i x y z (p.single i).le (r.single i).le (q.swap.single i).le
end

lemma miss_value (hx : changes T x) (v : Y) : ∃ h, v ≠ T h x :=
begin
  obtain ⟨i,j,ne⟩ := hx,
  by_cases e : v = T i x,
  { exact ⟨j,λ h,ne (e.symm.trans h)⟩ },
  { exact ⟨i,e⟩ }
end

lemma square.misses (full : square T x y) (hx : changes T x)
  (hy : changes T y) (f : X → Y) :
  ∃ h, f x ≠ T h x ∧ f y ≠ T h y :=
begin
  obtain ⟨i,hi⟩ := miss_value hx (f x),
  obtain ⟨j,hj⟩ := miss_value hy (f y),
  obtain ⟨h,h₁,h₂⟩ := full i j,
  exact ⟨h,by rw [h₁]; exact hi,by rw [h₂]; exact hj⟩
end

lemma no_constant (hl : below T L) (hx : changes T x) (hy : changes T y)
  (p : cycle T L x y a c b d) (full : square T x y) (z : X) :
  changes T z :=
begin
  by_contra hz,
  have hx' := hx,
  obtain ⟨i,_,_⟩ := hx',
  obtain ⟨h,h₁,h₂⟩ := full.misses hx hy (L (obs T i z)),
  have e : T i z = T h z := by_contradiction (λ v,hz ⟨i,h,v⟩),
  rw [eq_obs e] at h₁ h₂,
  have mx : hit (L (obs T h z)) (obs T h x) = 0 := hit_no h₁,
  have my : hit (L (obs T h z)) (obs T h y) = 0 := hit_no h₂,
  apply triangle hl h x y z (p.single h).le,
  { rw [my,add_zero], exact hit_le _ _ },
  { rw [mx,zero_add], exact hit_le _ _ }
end

lemma no_third (hl : below T L) (hx : changes T x) (hy : changes T y)
  (p : cycle T L x y a c b d) (full : square T x y) (v : Y) :
  v = a ∨ v = c :=
begin
  by_contra nv,
  let z := (x,v),
  obtain ⟨h,h₁,h₂⟩ := full.misses hx hy (L z),
  have mx : L (obs T h x) x ≠ v,
  { rw [copies hl], intro e, exact nv (e ▸ p.first.2 h) },
  have my : L (obs T h y) x ≠ v,
  { intro e, unfold obs at e, cases p.second.2 h with b' d',
    { rw [b',p.bc] at e, exact nv (or.inr e.symm) },
    { rw [d',p.da] at e, exact nv (or.inl e.symm) } },
  by_cases m : L (obs T h y) x = T h x,
  { have u : L (obs T h x) y ≠ T h y,
    { intro u,
      have ht := p.single h,
      have one : hit (L (obs T h x)) (obs T h y) = 1 := hit_yes u,
      have two : hit (L (obs T h y)) (obs T h x) = 1 := hit_yes m,
      rw [one,two] at ht, exact absurd ht (by norm_num) },
    exact (back hl h y x z u my mx).elim h₂ h₁ },
  { exact (back hl h x y z m mx my).elim h₁ h₂ }
end

lemma letters.replace (hc : letters T x a c) {i j : H} (e : T i x ≠ T j x) :
  letters T x (T i x) (T j x) :=
begin
  refine ⟨e,λ h,_⟩,
  cases hc.2 i with u u; cases hc.2 j with v v;
    rw [u,v] at e ⊢,
  { exact absurd rfl e },
  { exact hc.2 h },
  { exact (hc.2 h).symm },
  { exact absurd rfl e }
end

lemma missing_implies_path (p : cycle T L x y a c b d) (diff : different T x y)
  (hole : ¬ square T x y) : path T x y :=
begin
  obtain ⟨i,hi⟩ := not_forall.mp hole,
  obtain ⟨j,hj⟩ := not_forall.mp hi,
  have nx : T j x ≠ T i x := λ e,hj ⟨j,e,rfl⟩,
  have ny : T i y ≠ T j y := λ e,hj ⟨i,rfl,e⟩,
  have lx := p.first.replace nx, have ly := p.second.replace ny,
  refine ⟨T j x,T i x,T i y,T j y,lx,ly,_,⟨j,rfl,rfl⟩,⟨i,rfl,rfl⟩,hj⟩,
  by_contra hn,
  have equivs : ∀ h, T h x = T j x ↔ T h y = T j y,
  { intro h, split,
    { intro he, exact (ly.2 h).resolve_left (λ v, hn ⟨h,he,v⟩) },
    { intro he, exact (lx.2 h).resolve_right (λ v,hj ⟨h,v,he⟩) } },
  apply same_iff.mp _ diff,
  intros h k, split,
  { intro he, cases lx.2 k with v v,
    { exact ((equivs h).mp (he.trans v)).trans ((equivs k).mp v).symm },
    { have ok : ∀ l, T l x = T i x → T l y = T i y :=
        λ l u, (ly.2 l).resolve_right (λ w,hj ⟨l,u,w⟩),
      exact (ok h (he.trans v)).trans (ok k v).symm } },
  { intro he, cases ly.2 k with v v,
    { have ok : ∀ l, T l y = T i y → T l x = T i x :=
        λ l u, (lx.2 l).resolve_left (λ w,hn ⟨l,w,u⟩),
      exact (ok h (he.trans v)).trans (ok k v).symm },
    { exact ((equivs h).mpr (he.trans v)).trans ((equivs k).mpr v).symm } }
end

/-- The structural alternatives forced by a deterministic one-record
    learner of excess below 2/7. In the full square the entire available
    alphabet has size two and every input is nonconstant. -/
theorem one_sample_necessity (hl : below T L) :
  (∀ x, changes T x → identifying T x) ∨
    (∃ x y, changes T x ∧ changes T y ∧ different T x y ∧
      (∀ z, changes T z → same_part T x z ∨ same_part T y z) ∧
      (path T x y ∨
        (square T x y ∧ (∀ z, changes T z) ∧
          ∃ a c : Y, a ≠ c ∧ ∀ v, v = a ∨ v = c))) :=
begin
  by_cases h : ∃ x y, changes T x ∧ changes T y ∧ different T x y,
  { obtain ⟨x,y,hx,hy,diff⟩ := h,
    obtain ⟨a,c,b,d,p⟩ := different_cycle hl hx hy diff,
    refine or.inr ⟨x,y,hx,hy,diff,covered hl hx hy diff,_⟩,
    by_cases full : square T x y,
    { exact or.inr ⟨full,no_constant hl hx hy p full,a,c,p.first.1,no_third hl hx hy p full⟩ },
    { exact or.inl (missing_implies_path p diff full) } },
  { left, intros x hx i j eq, ext z,
    by_contra ne,
    exact h ⟨x,z,hx,⟨i,j,ne⟩,or.inr ⟨i,j,ne,eq⟩⟩ }
end

end agnostic
end ds_audit
