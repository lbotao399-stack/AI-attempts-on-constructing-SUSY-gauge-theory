import Paper.Symmetry
import Mathlib.Tactic

/-! Direct physical gamma Pin for signed hypercubic channel,
normalized exactly. Phases cancel only in conjugating graph
push; the original Majorana realForm is separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.StationaryHav
open Matrix Complex
open scoped BigOperators Matrix
abbrev Spin:=Matrix (Fin 4) (Fin 4) ℂ
abbrev SignedChannel:=Equiv.Perm (Fin 4)×(Fin 4→Bool)

/-- Conjugation by gammaFive*gamma_j flips just axis j. -/
def pinFlip (j:Fin 4):Spin:=Paper.gammaFive*Paper.gamma j

/-- Reflection normal (e_i-e_j)/sqrt(2) swaps coordinates.
The i=j case is deliberately identity and not zero. -/
def pinSwap(i j:Fin 4):Spin:=
  if i=j then 1 else ((Real.sqrt 2:ℝ)⁻¹:ℂ) •
    (Paper.gammaFive*(Paper.gamma i-Paper.gamma j))

/-- Deterministic factorization by fixing each input slot in
increasing order. f' = f∘swap(i, f⁻¹(p(i))). -/
def pinPermWord (p:Equiv.Perm (Fin 4)):List (Fin 4×Fin 4):=
  ((List.finRange 4).foldl (fun s i=>
    let j:=s.1.symm (p i)
    ((Equiv.swap i j).trans s.1,s.2++[(i,j)]))
    ((Equiv.refl (Fin 4)),([]:List (Fin 4×Fin 4)))).2

def pinPerm (p:Equiv.Perm (Fin 4)):Spin:=
  ((pinPermWord p).map fun ij=>pinSwap ij.1 ij.2).prod

def pinSigned (h:SignedChannel):Spin:=
  pinPerm h.1 * (((List.finRange 4).filter fun j=>!h.2 j).map pinFlip).prod

def physicalSign (h:SignedChannel)(j:Fin 4):ℤ:=if h.2 j then 1 else -1

/-- Actual improper channel sign, from permutation parity and
the number of physical negative axes. -/
def improper (h:SignedChannel):Prop:=
  (h.1.sign:ℤ)*(∏j:Fin 4,physicalSign h j)=-1

def physicalLift (h:SignedChannel)(x:Fin 4→ℤ):Fin 4→ℤ:=
  fun j=>physicalSign h (h.1.symm j)*x (h.1.symm j)

def physicalSpatial {N:ℕ+}(h:SignedChannel)(t x:Paper.Lattice N):Paper.Lattice N:=
  fun j=>t j+((physicalSign h (h.1.symm j):ℤ):ZMod N.val)*x (h.1.symm j)

def physicalSpatialInv {N:ℕ+}(h:SignedChannel)(t y:Paper.Lattice N):Paper.Lattice N:=
  fun j=>((physicalSign h j:ℤ):ZMod N.val)*(y (h.1 j)-t (h.1 j))

/-- Positive stored read of transformed original positive link.
A negative signed-axis image uses the predecessor. -/
def physicalPositiveRead {N:ℕ+}(h:SignedChannel)(t:Paper.Lattice N)
    (e:Paper.Lattice N×Fin 4):Paper.Lattice N×Fin 4:=
  let x:=physicalSpatial h t e.1
  let μ:=h.1 e.2
  (if h.2 e.2 then x else x-Paper.unitStep μ,μ)

def physicalPullback {N:ℕ+}(h:SignedChannel)(t:Paper.Lattice N)
    (U:Paper.GaugeField N)(e:Paper.Lattice N×Fin 4):Paper.SU2:=
  if h.2 e.2 then U (physicalPositiveRead h t e)
  else (U (physicalPositiveRead h t e))⁻¹

end Step17Source.Occupied.Marked.StationaryHav
