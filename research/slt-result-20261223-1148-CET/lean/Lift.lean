/-
Extending the alternative-color condition by one, at fixed width.
-/
import .Systems
noncomputable theory
namespace ds
namespace system
local attribute [instance] classical.prop_decidable
variables {I : Type} (H : system I)

def tuples := {w : I → H.E // ∃ z, H.row w z}
lemma finite_tuples : listed H.tuples := (H.fi.funspace H.fe).sub _

def route_at (i : I) : route H.tuples H.E H.V :=
  ⟨H.g i,λ t, t.val i,H.finite_tuples.tour⟩

def replace_row (x : I → edge H.tuples H.E) (c : copy H.tuples × H.Z) :=
  ∃ w, H.row w c.2 ∧ ∀ i, x i = old c.1 (w i) ∨ (H.route_at i).path c.1 (x i)

def lift : system I :=
{ E := edge H.tuples H.E,
  V := vertex H.tuples H.V,
  Z := copy H.tuples × H.Z,
  fi := H.fi,
  fe := let lc := listed_copy H.finite_tuples in
    (lc.prod H.fe).sum (lc.prod (H.finite_tuples.opt)),
  fv := ((listed_copy H.finite_tuples).prod H.fv).opt,
  fz := (listed_copy H.finite_tuples).prod H.fz,
  g := λ i, (H.route_at i).graph',
  row := H.replace_row,
  ex := begin
    cases H.ex with w hw, cases hw with z hz,
    let A : copy H.tuples := (trit.a,λ _,trit.a),
    exact ⟨λ i, old A (w i),(A,z),w,hz,λ i,or.inl rfl⟩
  end }

lemma lift_P (p : H.P) : H.lift.P :=
begin
  split,
  { intros i j ne,
    apply (routed_peels (H.route_at i) (H.route_at j) (p.1 i j ne) _).restrict,
    { intros e f h, cases h with x h, cases h with c h, cases h with hx h,
      cases hx with w hw, cases h with he hf, subst e, subst f,
      exact ⟨c.1,w i,w j,⟨w,c.2,hw.1,rfl,rfl⟩,hw.2 i,hw.2 j⟩ },
    { intro t, cases t.property with z hz, exact ⟨t.val,z,hz,rfl,rfl⟩ } },
  { intro i,
    apply (routed_color_peels (H.route_at i) (p.2 i)).restrict,
    intros e c h, cases h with x h, cases h with hx he, subst e,
    cases hx with w hw, exact ⟨w i,⟨w,hw.1,rfl⟩,hw.2 i⟩ }
end

lemma lift_R (p : H.R) : H.lift.R :=
begin
  apply H.lift.rooted_of_moves,
  intros x c hx i, cases hx with w hw,
  let r := H.route_at i,
  let q := H.fiber w c.2 i,
  have sub : ∀ a, r.join c.1 q a → H.lift.fiber x c i a,
  { intros a ha, refine ⟨put x i a,_,same_off.put _ _ _,put_self _ _ _⟩,
    cases ha with path ho,
    { refine ⟨w,hw.1,_⟩, intro j, by_cases eq : j = i,
      { subst j, rw put_self, exact or.inr path },
      { rw put_ne _ _ eq, exact hw.2 j } },
    { cases ho with e he, cases he with hf eq, subst a,
      cases hf with v hv, refine ⟨v,hv.1,_⟩,
      intro j, by_cases eq : j = i,
      { subst j, rw [put_self,hv.2.2], exact or.inl rfl },
      { rw [put_ne _ _ eq,hv.2.1 j eq], exact hw.2 j } } },
  have ok : r.join c.1 q (x i),
  { cases hw.2 i with ho hp,
    { exact or.inr ⟨w i,H.in_fiber hw.1 i,ho⟩ },
    { exact or.inl hp } },
  have attach := r.attach c.1 (p w _ hw.1 i),
  split,
  { cases attach.1 with e he, exact ⟨e,sub e he.1,he.2⟩ },
  { intros y hit ne, cases attach.2 _ ok y hit ne with b hb, 
    exact ⟨b,sub b hb.1,hb.2⟩ }
end

end system
end ds
namespace ds
namespace system
local attribute [instance] classical.prop_decidable
variables {I : Type} (H : system I)

lemma lift_C {r : ℕ} (p : H.C r) : H.lift.C (r+1) :=
begin
  intros x c hx l size, cases c with A z,
  cases hx with w hw, cases hw with hw keep,
  change H.row w z at hw,
  change ∀ i, x i = old A (w i) ∨ (H.route_at i).path A (x i) at keep,
  let pat : I → Prop := λ i, (H.route_at i).path A (x i),
  by_cases some_path : ∃ i ∈ l, pat i,
  { cases some_path with i hi, cases hi with hi yes,
    cases smaller_list hi with t ht,
    have small : t.length ≤ r := nat.le_of_succ_le_succ (ht.1.symm ▸ size : t.length.succ ≤ r+1),
    cases p _ _ hw t small with v hv, cases hv with y hv,
    let u : I → edge H.tuples H.E := λ j, if pat j then x j else old A (v j),
    refine ⟨u,(A,y),⟨v,hv.1,_⟩,λ eq, hv.2.1 (congr_arg prod.snd eq),_⟩,
    { intro j, by_cases pj : pat j,
      { exact or.inr (show (H.route_at j).path A (u j), by simp only [u,if_pos pj]; exact pj) },
      { exact or.inl (if_neg pj) } },
    { intros j hj, by_cases pj : pat j,
      { exact if_pos pj },
      { have ne : j ≠ i := λ eq, pj (eq.symm ▸ yes),
        have he : x j = old A (w j) := or.resolve_right (keep j) pj,
        show u j = x j,
        exact (if_neg pj).trans ((congr_arg (old A) (hv.2.2 _ (ht.2.1 j hj ne))).trans he.symm) } } },
  { let t : H.tuples := ⟨w,z,hw⟩,
    let B := target A t,
    have ne : B ≠ A,
    { intro eq, exact source_ne B t ((source_target A t).trans eq.symm) },
    let u : I → edge H.tuples H.E := λ j, old A (w j),
    refine ⟨u,(B,z),⟨w,hw,_⟩,λ eq, ne (congr_arg prod.fst eq),_⟩,
    { intro j, right,
      have take := (H.route_at j).on_take B t,
      have eq : (H.route_at j).take B t = u j :=
        congr_arg (λ C, old C (w j)) (source_target A t),
      rw eq at take, exact take },
    { intros j hj, exact (or.resolve_right (keep j) (λ hp, some_path ⟨j,hj,hp⟩)).symm } }
end

lemma lift_good {r : ℕ} (p : H.good r) : H.lift.good (r+1) :=
  ⟨H.lift_R p.1,H.lift_P p.2.1,H.lift_C p.2.2⟩

lemma grow (p : H.good 0) : ∀ n : ℕ, ∃ K : system I, K.good n :=
begin
  intro n, induction n with n ih,
  { exact ⟨H,p⟩ },
  { cases ih with K hK, exact ⟨K.lift,K.lift_good hK⟩ }
end

end system
end ds
