/-
The two deterministic policies. The upper tests use only the merged blank called miss.
-/
import .TwoDraw

noncomputable theory
open_locale big_operators classical
namespace ds_audit
namespace agnostic

variables {X Y H Z : Type} {T : H → X → Y} {L : X × Y → X → Y}

namespace duo
open tab

def path_rule : tab → tab → bits
| a    a    := (ff,ff)
| a    b    := (ff,tt)
| a    c    := (ff,ff)
| a    d    := (ff,tt)
| a    miss := (ff,ff)
| b    a    := (tt,tt)
| b    b    := (tt,ff)
| b    c    := (tt,ff)
| b    d    := (tt,ff)
| b    miss := (tt,ff)
| c    a    := (ff,ff)
| c    b    := (tt,ff)
| c    c    := (ff,ff)
| c    d    := (tt,ff)
| c    miss := (ff,ff)
| d    a    := (ff,tt)
| d    b    := (ff,tt)
| d    c    := (tt,tt)
| d    d    := (ff,tt)
| d    miss := (ff,tt)
| miss a    := (ff,ff)
| miss b    := (tt,ff)
| miss c    := (ff,ff)
| miss d    := (ff,tt)
| miss miss := (ff,ff)
| _    _    := (ff,ff)

def box_rule : tab → tab → bits
| a    a    := (ff,ff)
| a    b    := (ff,ff)
| a    c    := (ff,ff)
| a    d    := (ff,tt)
| b    a    := (tt,tt)
| b    b    := (tt,tt)
| b    c    := (tt,ff)
| b    d    := (tt,tt)
| c    a    := (ff,ff)
| c    b    := (tt,ff)
| c    c    := (tt,ff)
| c    d    := (tt,ff)
| d    a    := (ff,tt)
| d    b    := (tt,tt)
| d    c    := (ff,tt)
| d    d    := (ff,tt)
| _    _    := (ff,ff)

def path_loss (t : bits) (A B C D E : ℝ) :=
  let M := A+B+C+D+E in
  (B-A)*(M^2*digit t.1 - (B*(M+C+E)+2*C*D)) +
  (D-C)*(M^2*digit t.2 - (D*(M+A+E)+2*A*B))

lemma path_formula (t : bits) (A B C D E : ℝ) :
   regret path_rule t A B C D E = path_loss t A B C D E :=
begin
  simp [regret,path_loss,mix,path_rule,value],
  ring
end

/-- Two observed bits, with a cycle when one of the inputs is missed. -/
def box_loss (t : bits) (A B C D : ℝ) :=
  let M := A+B+C+D in
  (B-A)*(M^2*digit t.1 - (B*(M+C+D)+C*(C+D))) +
  (D-C)*(M^2*digit t.2 - (D*(M+A+B)+B*(A+B)))

lemma box_formula (t : bits) (A B C D : ℝ) :
   regret box_rule t A B C D 0 = box_loss t A B C D :=
begin
  simp [regret,box_loss,mix,box_rule,value],
  ring
end

lemma path_swap (A B C D E : ℝ) :
  path_loss (ff,tt) A B C D E = path_loss (tt,ff) C D A B E :=
by simp [path_loss]; ring

/-- Rotate a → c → b → d → a, and the target as well. -/
lemma box_rotate (i j : bool) (A B C D : ℝ) :
  box_loss (i,j) A B C D = box_loss (bnot j,i) D C A B :=
by simp [box_loss]; ring

end duo

end agnostic
end ds_audit
