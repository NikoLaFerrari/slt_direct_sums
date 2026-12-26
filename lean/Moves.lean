/-
Single-factor moves. All preserve the bit vector except the last,
which flips one bit when that graph's selected endpoint is the root.
-/
import .Marginal
noncomputable theory
namespace ds
open input
namespace system
variables {I : Type} (H : system I)

def mobile (s : H.sample) (a : input I) :=
  ∃ t : H.sample, t.b = s.b ∧ move (H.read s) (H.read t) a

lemma move_slot (s : H.sample) (i : I) (b : bool) (act : b = s.b i) :
  H.mobile s (slot i b) :=
begin
  cases (H.g i).change (s.hit i) with y hy,
  have hs : ∀ j, (H.g j).hit (s.w j) (put s.x i y j),
  { intro j, by_cases eq : j = i,
    { subst j, rw put_self, exact hy.1 },
    { rw put_ne _ _ eq, exact s.hit _ } },
  let t : H.sample := ⟨s.w,s.z,s.b,put s.x i y,s.mem,hs⟩,
  refine ⟨t,rfl,_,_⟩,
  { intro h, have e := H.read_slot h,
    rw [H.slot_active t i act,H.slot_active s i act] at e,
    exact hy.2 ((put_self _ _ _).symm.trans e) },
  { intros a ne, cases a with j j d,
    { refl },
    { by_cases eq : j = i,
      { subst j, have off : d ≠ s.b i := λ he, ne (congr_arg (slot i) (he.trans act.symm)),
        rw [read,read,H.slot_idle t _ off,H.slot_idle s _ off] },
      { have same : t.x j = s.x j := put_ne _ _ eq,
        rw [read,read,slotval,slotval,same] } },
    { refl }, { refl } }
end

lemma move_hue (p : H.all_colors) (s : H.sample) : H.mobile s hue :=
begin
  cases p _ _ s.mem with y hy,
  let t : H.sample := ⟨s.w,y,s.b,s.x,hy.1,s.hit⟩,
  refine ⟨t,rfl,λ eq,hy.2 (H.read_hue eq),_⟩,
  intros a ne, cases a,
  { refl }, { refl }, { exact false.elim (ne rfl) }, { refl }
end

lemma move_tag (p : H.R) (s : H.sample) (i : I) (act : s.x i ≠ (H.g i).root) :
  H.mobile s (tag i) :=
begin
  cases (p _ _ s.mem i).2 _ (H.in_fiber s.mem i) _ (s.hit i) act with e he,
  cases he.1 with w hw,
  have hs : ∀ j, (H.g j).hit (w j) (s.x j),
  { intro j, by_cases eq : j = i,
    { subst j, rw hw.2.2, exact he.2.2 },
    { rw hw.2.1 j eq, exact s.hit _ } },
  let t : H.sample := ⟨w,s.z,s.b,s.x,hw.1,hs⟩,
  refine ⟨t,rfl,λ h,he.2.1 (hw.2.2.symm.trans (H.read_tag h).2),_⟩,
  intros a ne, cases a with j j d,
  { have same : t.w j = s.w j := hw.2.1 j (λ h,ne (congr_arg tag h)),
    rw [read,read,same] },
  { refl }, { refl }, { refl }
end

lemma flip_tag (s : H.sample) (i : I) (idle : s.x i = (H.g i).root) :
  ∃ t : H.sample, t.b = put s.b i (bnot (s.b i)) ∧ move (H.read s) (H.read t) (tag i) :=
begin
  let t : H.sample := ⟨s.w,s.z,put s.b i (bnot (s.b i)),s.x,s.mem,s.hit⟩,
  have flip : t.b i = bnot (s.b i) := put_self _ _ _,
  refine ⟨t,rfl,λ h,bool_other (s.b i) (flip.symm.trans (H.read_tag h).1),_⟩,
  intros a ne, cases a with j j d,
  { have same : t.b j = s.b j := put_ne _ _ (λ h,ne (congr_arg tag h)),
    rw [read,read,same] },
  { by_cases eq : j = i,
    { subst j, have same : t.x i = s.x i := rfl,
      rw [read,read,slotval,slotval,same,idle,if_t_t,if_t_t] },
    { have same : t.b j = s.b j := put_ne _ _ eq,
      rw [read,read,slotval,slotval,same] } },
  { refl }, { refl }
end

end system
end ds
