/-
Single-block moves, including both directions of the singleton move.
-/
import .Allocation
noncomputable theory
namespace ds
local attribute [instance] classical.prop_decidable
namespace card
variables {J E V : Type} {g : graph E V} {a t : card J E V} {b : bool} {j : J}

def step (g : graph E V) (a t : card J E V) (b : bool) (j : J) :=
  t.show_at g b j ≠ a.show_at g b j ∧
  ∀ c v, c ≠ b ∨ v ≠ j → t.show_at g c v = a.show_at g c v

lemma away' (a : card J E V) (g : graph E V) (b : bool) {v : J} (ne : v ≠ j)
  (d : a.name b = none ∨ a.name b = some j) : a.show_at g b v = none :=
begin
  apply a.away, intro h, cases d with e e,
  { rw h at e, cases e },
  { exact ne (option.some.inj (h.symm.trans e)) }
end

lemma retag (q : a.q = none) (d : a.p = none ∨ a.p = some j) {v : option J}
  (nv : v = none ∨ v = some j) (ne : a.p ≠ v) :
  step g a ⟨a.e,a.x,v,a.q⟩ ff j :=
begin
  let t : card J E V := ⟨a.e,a.x,v,a.q⟩, split,
  { intro eq, apply ne, cases d with e e,
    { rw e, cases nv with n n, { exact n.symm },
      { exact e.symm.trans ((t.presence g eq n).1.trans n.symm) } },
    { exact e.trans (a.presence g eq.symm e).1.symm } },
  { intros c w h, cases c,
    { have u := or.resolve_left h (λ h,h rfl),
      exact (t.away' g ff u nv).trans (a.away' g ff u d).symm },
    { exact (t.nowhere g (show t.name tt = none,from q) w).trans (a.nowhere g (show a.name tt = none,from q) w).symm } }
end

lemma edge_step (p : a.p = some j) {e : E} (ne : e ≠ a.e) :
  step g a ⟨e,a.x,a.p,a.q⟩ ff j :=
begin
  let t : card J E V := ⟨e,a.x,a.p,a.q⟩, split,
  { intro eq, exact ne (t.tag_same g p p eq).1 },
  { intros c w h, cases c,
    { have u := or.resolve_left h (λ h,h rfl),
      exact (t.away' g ff u (or.inr p)).trans (a.away' g ff u (or.inr p)).symm },
    { refl } }
end

lemma endpoint (h : legal g a) (p : a.p ≠ none) (q : a.q = none ∨ a.q = some j) :
  ∃ t, legal g t ∧ t.e = a.e ∧ t.p = a.p ∧
       (t.q = none ∨ t.q = some j) ∧ step g a t tt j :=
begin
  cases g.change h.1 with x hx,
  let v : option J := if x = g.root then none else some j,
  have r : v = none ↔ x = g.root,
  { dsimp only [v], by_cases eq : x = g.root, 
    { rw if_pos eq, exact ⟨λ _,eq,λ _,rfl⟩ },
    { rw if_neg eq, exact ⟨λ e,by cases e,λ h,false.elim (eq h)⟩ } },
  have nv : v = none ∨ v = some j,
  { by_cases eq : x = g.root,
    { exact or.inl (r.2 eq) }, { exact or.inr (if_neg eq) } },
  let t : card J E V := ⟨a.e,x,a.p,v⟩,
  have l : legal g t := ⟨hx.1,r,λ e,false.elim (p e)⟩,
  refine ⟨t,l,rfl,rfl,nv,_,_⟩,
  { intro eq, apply hx.2, have w := t.see_value g eq,
    have y : ∀ c : card J E V, legal g c → (c.q = none ∨ c.q = some j) → 
        c.value g j = c.x,
    { intros c hc dc, unfold value, by_cases e : c.q = some j,
      { rw if_pos e },
      { rw if_neg e, exact (hc.2.1.1 (or.resolve_right dc e)).symm } },
    exact (y t l nv).symm.trans (w.trans (y a h q)) },
  { intros c w off, cases c,
    { have e : t.code g ff = a.code g ff,
      { rw [code,code], change sum.inl (a.e, if g.hit a.e g.root then none else v) = _,
        by_cases hit : g.hit a.e g.root,
        { rw [if_pos hit,if_pos hit] },
        { have u : a.q ≠ none := λ e,hit ((h.2.1.1 e) ▸ h.1),
          have u' : v ≠ none := λ e,hit ((r.1 e) ▸ hx.1),
          rw [if_neg hit,if_neg hit,or.resolve_left q u,or.resolve_left nv u'] } },
      unfold show_at, rw e, refl },
    { have u := or.resolve_left off (λ h,h rfl),
      exact (t.away' g tt u nv).trans (a.away' g tt u q).symm } }
end

end card
end ds
