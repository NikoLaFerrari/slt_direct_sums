/-
The first observation forces one of three shapes, and the second excludes the path, the square and exactly two names with a constant.
-/
import .SymbolSize
import .TwoGames

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace symbol
open duo

variables {K U V : Type} {S : K → U → V} {v w : ℝ} [nonempty H] [nonempty K]

lemma shared_changes (bad : ¬∀ z,identifying S z) : ∃ z, changes S z :=
begin
  by_contra v,
  apply bad, intros x i j _,
  funext z, exact by_contradiction (λ ne,v ⟨z,i,j,ne⟩)
end

lemma start (ns : ∃ x,changes T x) (all : ∀ x,identifying T x)
    (bad : ¬∀ z,identifying S z) (a : first_risk T v) (b : first_risk S v) :
   infinite Y ∧ regimes S ∧ v=1/4 :=
begin
  have eb : 1/4 ≤ v := inf_case b
     (by rintro u ⟨L,hL⟩; exact shared_lower hL bad),
  obtain ⟨_,_,_,_,_,finite,inf⟩ := one_sample_risk T ns,
  have no : infinite Y,
  { apply infinite.of_not_fintype, intro f, letI := f,
    have E := unique a (one_value (finite all f)),
    obtain ⟨x,i,j,nx⟩ := ns,
    letI : nonempty Y := ⟨T i x⟩,
    have hi : alpha (@fintype.card Y f) < 1/4 := below_quarter (npos Y),
    linarith only [E,hi,eb] },
  have hv := unique a (one_value (inf all no)),
  obtain ⟨u,⟨L,gu⟩,sm⟩ := b.2 (2/7) (by linarith only [hv]),
  have shape := (one_sample_risk S (shared_changes bad)).2.1.mp ⟨L,u,gu,sm⟩,
  exact ⟨no,shape,hv⟩
end

lemma shape_of_second (inj : function.injective S) (bad : ¬∀ z,identifying S z)
   (reg : regimes S) (a : symbol_value H w) (b : next_risk S w) :
   tracks S ∧ several K :=
begin
  obtain ⟨p,q,r⟩ := gaps a,
  rcases reg with base|⟨x,y,_,_,_,cov,h⟩,
  { have track : tracks S,
    { refine ⟨base,_,shared_changes bad⟩,
      by_contra hz, apply bad, intro z, exact base z (by_contradiction (λ v,hz ⟨z,v⟩)) },
    refine ⟨track,_⟩, by_contra few,
    have e := unique b (two_value (constant_two inj track few)),
    rcases p with l|l; linarith only [l,e] },
  obtain ⟨pathcase,boxcase,_⟩ := two_draw_intervals S x y cov,
  rcases h with path|⟨square,all,two⟩,
  { obtain ⟨lo,hi⟩ := inside b (pathcase path),
    rcases q with l|l; linarith only [l,lo,hi] },
  { obtain ⟨lo,hi⟩ := inside b (boxcase square all two),
    rcases r with l|l; linarith only [l,lo,hi] }
end

def equal_first_two (T : H → X → Y) (S : K → U → V) : Prop :=
  ∃ v w,first_risk T v ∧ first_risk S v ∧ next_risk T w ∧ next_risk S w

lemma force (inj : function.injective T) (inj' : function.injective S)
   (ns : ∃ x,changes T x) (all : ∀ x,identifying T x) (bad : ¬∀ z,identifying S z)
   (h : equal_first_two T S) :
   infinite Y ∧ tracks S ∧ several K ∧ same_size H K :=
begin
  obtain ⟨v,w,a,b,c,d⟩ := h,
  obtain ⟨inf,reg,hv⟩ := start ns all bad a b,
  have A := observe_symbol inj (λ x _,all x) ns (or.inr all),
  have sw := at_size A c,
  obtain ⟨track,many⟩ := shape_of_second inj' bad reg sw d,
  have B := observe_symbol inj' track.1 track.2.2 (or.inl many),
  exact ⟨inf,track,many,size_eq sw (at_size B d)⟩
end

lemma suffice (inj : function.injective T) (inj' : function.injective S)
   (ns : ∃ x,changes T x) (all : ∀ x,identifying T x)
   (h : infinite Y ∧ tracks S ∧ several K ∧ same_size H K) :
   equal_first_two T S :=
begin
  obtain ⟨inf,track,many,e⟩ := h,
  have A := observe_symbol inj (λ x _,all x) ns (or.inr all),
  have B := observe_symbol inj' track.1 track.2.2 (or.inl many),
  obtain ⟨w,c,d⟩ := shared_size A B e,
  obtain ⟨_,_,_,_,_,_,u⟩ := one_sample_risk T ns,
  obtain ⟨_,_,_,_,b,_⟩ := one_sample_risk S track.2.2,
  exact ⟨1/4,w,one_value (u all inf),one_value (b (not_all track) (or.inl track.1)),c,d⟩
end

end symbol

end agnostic
end ds_audit
