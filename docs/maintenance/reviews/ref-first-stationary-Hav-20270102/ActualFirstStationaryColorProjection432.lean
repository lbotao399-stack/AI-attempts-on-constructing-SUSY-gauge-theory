import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Explicit normalized adjacent SU2 adjoint Haar projection
for the actual first measured graph rank3/rank4 and scalar
rank2. The original Pauli basis is orthonormal under Tr/2.
Not a claim to elaborate the missing historical alias. -/
noncomputable section
namespace Step17Source.Occupied.Marked.StationaryHav
open scoped BigOperators

def colorδ (i j:Fin 3):ℂ:=if i=j then 1 else 0

def colorε (i j k:Fin 3):ℂ:=
  if i=j∨j=k∨i=k then 0 else
  if (i=0∧j=1∧k=2)∨(i=1∧j=2∧k=0)∨(i=2∧j=0∧k=1) then 1 else -1

abbrev ColorTensor (r:ℕ):=(Fin r→Fin 3)→ℂ

def firstColorProject2 (T:ColorTensor 2):ColorTensor 2:=
  fun x=>colorδ (x 0) (x 1) * (1/3:ℂ) *
    ∑i:Fin 3,T (fun _=>i)

def firstColorProject3 (T:ColorTensor 3):ColorTensor 3:=
  fun x=>colorε (x 0) (x 1) (x 2)*(1/6:ℂ)*
    ∑y:Fin 3→Fin 3,colorε (y 0) (y 1) (y 2)*T y

def firstColorPairBasis (i:Fin 3)(x:Fin 4→Fin 3):ℂ:=
  if i=0 then colorδ (x 0) (x 1)*colorδ (x 2) (x 3) else
  if i=1 then colorδ (x 0) (x 2)*colorδ (x 1) (x 3) else
    colorδ (x 0) (x 3)*colorδ (x 1) (x 2)

def firstColorGramInverse (i j:Fin 3):ℂ:=
  (if i=j then 1/6 else 0)-(1/30:ℂ)

def firstColorProject4 (T:ColorTensor 4):ColorTensor 4:=
  fun x=>∑i:Fin 3,∑j:Fin 3,firstColorPairBasis i x * firstColorGramInverse i j *
    ∑y:Fin 4→Fin 3,firstColorPairBasis j y*T y

/-- Exact normalization in the actual Pauli coordinate basis.
The real invariant tensors' Gram equals diag9/off3. -/
theorem firstColorGramInverse_check (i j:Fin 3):
    (∑l:Fin 3,(if i=l then (9:ℂ) else 3)*firstColorGramInverse l j)=colorδ i j:=by
  fin_cases i <;> fin_cases j <;> norm_num [firstColorGramInverse,colorδ,Fin.sum_univ_three]

/-- Insert the actual color-ordered graph tensor (input
argument slots first, endpoint output colors last). Borel
path values and spin labels are not averaged inside this formula. -/
def firstColorGraphDegreeOne (B:(Fin 1→Fin 3)→Fin 3→Fin 3→ℂ)
    (c:Fin 1→Fin 3)(i j:Fin 3):ℂ:=
  firstColorProject3
    (fun x=>B (fun _=>x 0) (x 1) (x 2)) ![c 0,i,j]

def firstColorGraphDegreeTwo (B:(Fin 2→Fin 3)→Fin 3→Fin 3→ℂ)
    (c:Fin 2→Fin 3)(i j:Fin 3):ℂ:=
  firstColorProject4
    (fun x=>B ![x 0,x 1] (x 2) (x 3)) ![c 0,c 1,i,j]

end Step17Source.Occupied.Marked.StationaryHav
