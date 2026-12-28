/-
A pair of different nontrivial label partitions must be binary. The
learner's arrows form one directed cycle on the four realized records.
-/
import .AgnosticArrows

noncomputable theory
open_locale classical
namespace ds_audit
namespace agnostic

variables {X Y H : Type} {T : H → X → Y} {L : X × Y → X → Y}
variables {x y : X} {a b c d : Y}

def changes (T : H → X → Y) (x : X) := ∃ h k, T h x ≠ T k x
def fork (T : H → X → Y) (x y : X) := ∃ h k, T h x ≠ T k x ∧ T h y = T k y
def different (T : H → X → Y) (x y : X) := fork T x y ∨ fork T y x
def same_part (T : H → X → Y) (x y : X) := ∀ h k, T h x = T k x ↔ T h y = T k y

lemma same_iff : same_part T x y ↔ ¬ different T x y :=
begin
  split,
  { rintro hp (⟨h,k,ne,e⟩|⟨h,k,ne,e⟩),
    { exact ne ((hp h k).mpr e) },
    { exact ne ((hp h k).mp e) } },
  { intro hp, intros h k,
    exact ⟨λ e, by_contradiction (λ ne,hp (or.inr ⟨h,k,ne,e⟩)),
      λ e, by_contradiction (λ ne,hp (or.inl ⟨h,k,ne,e⟩))⟩ }
end

def letters (T : H → X → Y) (x : X) (a c : Y) : Prop :=
  a ≠ c ∧ ∀ h, T h x = a ∨ T h x = c

structure cycle (T : H → X → Y) (L : X × Y → X → Y) (x y : X) (a c b d : Y) : Prop :=
(first : letters T x a c)
(second : letters T y b d)
(ab : L (x,a) y = b)
(bc : L (y,b) x = c)
(cd : L (x,c) y = d)
(da : L (y,d) x = a)

lemma cycle.swap (p : cycle T L x y a c b d) : cycle T L y x b d c a :=
  ⟨p.second,⟨p.first.1.symm,λ h,(p.first.2 h).symm⟩,p.bc,p.cd,p.da,p.ab⟩

lemma eq_obs {h k : H} (e : T h x = T k x) : obs T h x = obs T k x :=
by { unfold obs,rw [e] }

lemma change_from (hy : changes T y) (h : H) : ∃ l, T h y ≠ T l y :=
begin
  obtain ⟨m,n,hm⟩ := hy,
  by_cases e : T h y = T m y,
  { exact ⟨n,λ v,hm (e.symm.trans v)⟩ },
  { exact ⟨m,e⟩ }
end

lemma choose_missed (L : X × Y → X → Y) (hp : fork T x y) :
  ∃ h k, T h x ≠ T k x ∧ T h y = T k y ∧ L (obs T h y) x ≠ T h x :=
begin
  obtain ⟨h,k,ne,e⟩ := hp,
  by_cases v : L (obs T h y) x = T h x,
  { exact ⟨k,h,ne.symm,e.symm,by rw [← eq_obs e,v]; exact ne⟩ },
  { exact ⟨h,k,ne,e,v⟩ }
end

lemma at_most_two (hl : below T L) {h : H}
  (miss : L (obs T h y) x ≠ T h x) (hy : changes T y) {k : H}
  (ne : T h x ≠ T k x) (eq : T h y = T k y) :
  L (obs T h y) x = T k x :=
begin
  obtain ⟨l,he⟩ := change_from hy h,
  have back₁ := other hl h l x y miss he,
  by_contra v,
  rw [eq_obs eq] at v,
  have back₂ := other hl k l x y v (λ w,he (eq.trans w)),
  exact ne (back₁.symm.trans back₂)
end

lemma complete_cycle (hl : below T L) {h k : H}
  (miss : L (obs T h y) x ≠ T h x) (hy : changes T y)
  (ne : T h x ≠ T k x) (eq : T h y = T k y) {l : H}
  (he : T h y ≠ T l y) : L (obs T k x) y = T l y :=
begin
  have ha := (edge hl h x y).resolve_right miss,
  have hc := at_most_two hl miss hy ne eq,
  have hd := other hl h l x y miss he,
  by_cases v : T l x = T h x,
  { have m : L (obs T l x) y ≠ T l y := by rw [eq_obs v,ha]; exact he,
    exact other hl l k y x m (λ w,ne (v.symm.trans w)) },
  { have m : L (obs T l y) x ≠ T l x := by rw [hd]; exact λ w,v w.symm,
    have u := other hl l h x y m he.symm,
    rw [hc] at u,
    rw [eq_obs u], exact (edge hl l x y).resolve_right m }
end

lemma fork_cycle (hl : below T L) (hp : fork T x y) (hy : changes T y) :
  ∃ a c b d, cycle T L x y a c b d :=
begin
  obtain ⟨h,k,ne,e,miss⟩ := choose_missed L hp,
  obtain ⟨l,he⟩ := change_from hy h,
  have hc := at_most_two hl miss hy ne e,
  have hd := other hl h l x y miss he,
  have hb : ∀ j, T j y = T h y ∨ T j y = T l y,
  { intro j, apply or_iff_not_imp_left.mpr, intro hj,
    exact (complete_cycle hl miss hy ne e (λ w,hj w.symm)).symm.trans
      (complete_cycle hl miss hy ne e he) },
  refine ⟨T h x,T k x,T h y,T l y,⟨ne,_⟩,⟨he,hb⟩,
    (edge hl h x y).resolve_right miss,hc,complete_cycle hl miss hy ne e he,hd⟩,
  intro j, cases hb j with hj hj,
  { by_cases u : T h x = T j x,
    { exact or.inl u.symm },
    { exact or.inr ((at_most_two hl miss hy u hj.symm).symm.trans hc) } },
  { by_cases u : L (obs T j y) x = T j x,
    { rw [eq_obs hj,hd] at u, exact or.inl u.symm },
    { have back := other hl j h x y u (λ v,he (v.symm.trans hj)),
      exact or.inr (back.symm.trans hc) } }
end

lemma different_cycle (hl : below T L) (hx : changes T x) (hy : changes T y)
  (hp : different T x y) : ∃ a c b d, cycle T L x y a c b d :=
begin
  cases hp with u v,
  { exact fork_cycle hl u hy },
  { obtain ⟨a,c,b,d,p⟩ := fork_cycle hl v hx, exact ⟨b,d,c,a,p.swap⟩ }
end

lemma cycle.single (p : cycle T L x y a c b d) (h : H) :
  hit (L (obs T h x)) (obs T h y) + hit (L (obs T h y)) (obs T h x) = 1 :=
begin
  unfold hit obs,
  cases p.first.2 h with hx hx; cases p.second.2 h with hy hy;
    simp [hx,hy,p.ab,p.bc,p.cd,p.da,p.first.1,p.first.1.symm,p.second.1,p.second.1.symm]
end

end agnostic
end ds_audit
