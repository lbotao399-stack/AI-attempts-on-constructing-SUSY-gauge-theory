import ActualOrdinaryStationaryNextQuarticResidual432
import ActualClassicalFullHPositiveFaceRecord432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Actual output positive stored link/color unit. This is not an
independent fitted source direction, nor a fermion/AP mode. -/
def actualOrdinaryOutputUnit432 (e:ActualStationaryLink M×Fin 3):
    FirstStationaryPotential M :=
  fun f=>if f=e then 1 else 0

def actualOrdinaryNextQuarticPolarized432 {K3 K4 New3:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (record3:K3→ActualOrdinaryClassicalC3Record N)
    (record4:K4→ActualOrdinaryClassicalC4Record N)
    (new3:New3→ActualOrdinaryClassicalC3Record M)
    (B:Fin 4→FirstStationaryPotential M):ℝ:=
  let R:=actualOrdinaryNextQuarticResidual432 gaugeHs step row data cutF T record3 record4 new3
  (∑ S:Finset (Fin 4),(-1:ℝ)^(4-S.card)*R (∑ j∈S,B j))/24

/-- Finite mesh anchor: the last occurrence is at the actual zero
output origin. No |Λ| divisor and no choice of shortest cover lift. -/
def actualOrdinaryC3AnchoredMesh432 {Key:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (record:Key→ActualOrdinaryClassicalC3Record N)
    (z:Fin 2→Paper.Lattice M)(a:Fin 3→Fin 4)(c:Fin 3→Fin 3):ℝ:=
  actualOrdinaryNextCubicPolarized432 gaugeHs step row data cutF T record
    (actualOrdinaryOutputUnit432 ((z 0,a 0),c 0))
    (actualOrdinaryOutputUnit432 ((z 1,a 1),c 1))
    (actualOrdinaryOutputUnit432 ((0,a 2),c 2))

def actualOrdinaryC4AnchoredMesh432 {K3 K4 New3:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (record3:K3→ActualOrdinaryClassicalC3Record N)
    (record4:K4→ActualOrdinaryClassicalC4Record N)
    (new3:New3→ActualOrdinaryClassicalC3Record M)
    (z:Fin 3→Paper.Lattice M)(a:Fin 4→Fin 4)(c:Fin 4→Fin 3):ℝ:=
  actualOrdinaryNextQuarticPolarized432 gaugeHs step row data cutF T record3 record4 new3
    (fun j=>actualOrdinaryOutputUnit432 ((Fin.lastCases 0 z j,a j),c j))

/-- Literal actual invariant color epsilon (in the real iPauli
axes of the physical gauge expansion, not the spin charge form). -/
def actualClassicalEpsilon432 (c:Fin 3→Fin 3):ℝ:=
  if c 0=c 1 ∨ c 0=c 2 ∨ c 1=c 2 then 0
  else if (c 0=0 ∧ c 1=1) ∨ (c 0=1 ∧ c 1=2) ∨ (c 0=2 ∧ c 1=0) then 1 else -1

def actualClassicalColorPairTensor432 (b:Fin 3)(c:Fin 4→Fin 3):ℝ:=
  if b=0 then if c 0=c 1 ∧ c 2=c 3 then 1 else 0
  else if b=1 then if c 0=c 2 ∧ c 1=c 3 then 1 else 0
  else if c 0=c 3 ∧ c 1=c 2 then 1 else 0

def actualClassicalRank4ColorSample432 (b:Fin 3):Fin 4→Fin 3:=
  if b=0 then ![0,0,1,1]
  else if b=1 then ![0,1,0,1]
  else ![0,1,1,0]

/-- Genuine relative cover keys retain all lifted offsets before
periodization and all H channels after the nonlinear face map. -/
abbrev ActualClassicalC3CoverKey432 (M:ℕ+):=
  Paper.Lattice M × (Fin 2→Fin 4→ℤ) × (Fin 3→ActualStationaryPlane)
abbrev ActualClassicalC4CoverKey432 (M:ℕ+):=
  Paper.Lattice M × (Fin 3→Fin 4→ℤ) × (Fin 4→ActualStationaryPlane) × Fin 3

/-- Runtime bank from the ACTUAL universal Laurent/Fourier lifted
tensor, before physical H averaging. Its identity to the finite
mesh residual is the actual cover-source theorem, not a hypothesis
inferred from these constructors or from one finite mesh. -/
def actualClassicalC3CoverRecord432
    (t:(Fin 2→Fin 4→ℤ)→(Fin 3→ActualStationaryPlane)→(Fin 3→Fin 3)→ℝ)
    (key:ActualClassicalC3CoverKey432 M):ActualOrdinaryClassicalC3Record M where
  root:=key.1
  route j:=canonicalRoute (Fin.lastCases 0 key.2.1 j)
  plane:=key.2.2
  coeff:=t key.2.1 key.2.2 id
  tint:=actualClassicalEpsilon432

def actualClassicalC4CoverRecord432
    (t:(Fin 3→Fin 4→ℤ)→(Fin 4→ActualStationaryPlane)→(Fin 4→Fin 3)→ℝ)
    (key:ActualClassicalC4CoverKey432 M):ActualOrdinaryClassicalC4Record M where
  root:=key.1
  route j:=canonicalRoute (Fin.lastCases 0 key.2.1 j)
  plane:=key.2.2.1
  coeff:=t key.2.1 key.2.2.1 (actualClassicalRank4ColorSample432 key.2.2.2)
  tint:=actualClassicalColorPairTensor432 key.2.2.2

def actualClassicalC3NextPrior432
    (t:(Fin 2→Fin 4→ℤ)→(Fin 3→ActualStationaryPlane)→(Fin 3→Fin 3)→ℝ):
    ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→ActualOrdinaryClassicalC3Record M:=
  actualClassicalC3HRecordBank432 (actualClassicalC3CoverRecord432 t)

def actualClassicalC4NextPrior432
    (t:(Fin 3→Fin 4→ℤ)→(Fin 4→ActualStationaryPlane)→(Fin 4→Fin 3)→ℝ):
    ActualClassicalC4CoverKey432 M×ActualStationaryHChannel→ActualOrdinaryClassicalC4Record M:=
  actualClassicalC4HRecordBank432 (actualClassicalC4CoverRecord432 t)

end Step17Source.Occupied.Marked
