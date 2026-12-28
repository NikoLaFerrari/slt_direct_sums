/-
One-observation rules on the full product domain. A valid observed name
is always used. For two names the cross predictions form a cycle.
-/
import .AgnosticRestriction

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

variables [nonempty H]

def decoded (T : H → X → Y) (x : X) (y : Y) : H :=
  if e : matched T (x,y) then classical.some e
  else classical.choice (by apply_instance : nonempty H)

lemma name_ok (ht : tracks T) {x : X} {y : Y} {i : H}
    (eq : T i x=y) (hx : changes T x) : T (decoded T x y) = T i :=
begin
  have E : matched T (x,y) := ⟨i,eq⟩,
  unfold decoded, rw [dif_pos E],
  exact ht.1 x hx _ _ ((classical.some_spec E).trans eq.symm)
end

def first_name (T : H → X → Y) (z : pair_record X Y) :=
  decoded T z.1.1 z.2.1
def second_name (T : H → X → Y) (z : pair_record X Y) :=
  decoded T z.1.2 z.2.2

lemma names_ok (ht : tracks T) (h : H × H) (z : pair_record X Y) (e : tensor T h z.1=z.2) :
    (changes T z.1.1 → T (first_name T z)=T h.1) ∧
    (changes T z.1.2 → T (second_name T z)=T h.2) :=
  ⟨name_ok ht (congr_arg prod.fst e),name_ok ht (congr_arg prod.snd e)⟩

lemma half_upper (ht : tracks T) : ∃ L, guarantee (tensor T) L (1/2) :=
begin
  let K := λ z,(first_name T z,second_name T z),
  have pr : preserves T K (λ _,none),
  { intros h z e, obtain ⟨a,b⟩ := names_ok ht h z e, exact ⟨a,b,by simp,by simp⟩ },
  exact ⟨_,to_upper pr _ (λ h,rfl)⟩
end

/-- If there are precisely two functions, there is a uniform way to
decode an antipodal name. Several indices can denote the same function. -/
lemma opposite (ht : tracks T) (small : ¬at_least_three T) :
  ∃ flip : H → H, ∀ h j, T h ≠ T j → T (flip j)=T h :=
begin
  obtain ⟨x,i,j,ne⟩ := ht.2.2,
  have diff : T i ≠ T j := λ h, ne (congr_fun h x),
  have dich : ∀ k, T k=T i ∨ T k=T j,
  { intro k, by_contra v,
    exact small ⟨i,j,k,diff,λ e,v (or.inr e.symm),λ e,v (or.inl e)⟩ },
  refine ⟨λ k,if T k=T i then j else i,_⟩,
  intros h k e, split_ifs with hk,
  { exact ((dich h).resolve_left (λ f,e (f.trans hk.symm))).symm },
  { have kj := (dich k).resolve_left hk,
    exact ((dich h).resolve_right (λ f,e (f.trans kj.symm))).symm }
end

lemma third_upper (ht : tracks T) (small : ¬at_least_three T) :
    ∃ L, guarantee (tensor T) L (1/3) :=
begin
  obtain ⟨flip,flip_ok⟩ := opposite ht small,
  let decide := λ h : H × H, if T h.1 = T h.2 then some tt else some ff,
  let K := λ z : pair_record X Y,
    (if changes T z.1.1 then first_name T z else flip (second_name T z),
     if changes T z.1.2 then second_name T z else first_name T z),
  have pr : preserves T K decide,
  { intros h z e, obtain ⟨a,b⟩ := names_ok ht h z e,
    dsimp only [K,decide], refine ⟨_,_,_,_⟩,
    { intro x, rw [if_pos x,a x] },
    { intro y, rw [if_pos y,b y] },
    { intros x y v, rw [if_neg y,a x], split_ifs at v; [assumption,contradiction] },
    { intros x y v, rw [if_neg x], apply flip_ok, rw [b y],
      split_ifs at v; [contradiction,assumption] } },
  refine ⟨_,to_upper pr _ _⟩, intro h, dsimp [decide], split_ifs; exact rfl
end

end agnostic
end ds_audit
