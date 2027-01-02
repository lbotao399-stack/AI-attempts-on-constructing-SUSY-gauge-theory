import ActualChronologicalPhysicalHeldChart432
import ActualNativeFieldPaperReindex432
import Paper.Functional

/-! Exact actual held physical coordinate core, no occupied
repair/Wick dependency. Numerical chart and Gaussian unchanged. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open Matrix
open scoped BigOperators Matrix
variable {N:ℕ+}{I R:Type}[Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

/-- Fixed actual chart: all active windows/rows, chosen true used
coordinates, copied and frozen physical links. No unrelated precision
or actual gauge field can be supplied at evaluation. -/
structure ActualFirstHeldPhysicalCoordinates (N:ℕ+)(I R:Type)
    [Fintype I][DecidableEq I][Fintype R] where
  w:Windows I (Link (N*2).val×Fin 3)
  rows:Rows (Link (N*2).val×Fin 3) R
  used:Finset I
  Ubar UF:Config (N*2).val
  frozen:Link (N*2).val→Bool
  unused:I→ℝ
  y:ℝ
  hy:0<y
  cut:Paper.Lattice (N*2)

namespace ActualFirstHeldPhysicalCoordinates
variable (A:ActualFirstHeldPhysicalCoordinates N I R)

def Q:Matrix A.used A.used ℝ:=
  actualHeldLocalPrecision A.w A.rows A.used A.y

def rawNative (z:A.used→ℝ):Config (N*2).val:=
  actualHeldNativeField A.w A.rows (Real.sqrt A.y)⁻¹ A.Ubar A.UF A.frozen
    (actualHeldCompletion A.used z A.unused)

def rawFine (z:A.used→ℝ):Paper.GaugeField (N*2):=
  actualNativeFieldToPaper (N*2) A.cut (A.rawNative z)

def rawMID (cutF:Paper.Lattice N)(z:A.used→ℝ):Config N.val:=
  sourceConfig N cutF (Paper.fermionLinks (A.rawFine z))

theorem Q_source (hC:(A.w.cov A.rows).PosDef):
    let C:=(actualUsedCoordinateWindow A.w A.used).cov A.rows
    C.PosDef ∧ A.Q.PosDef ∧ (A.y•A.Q)*C=1:=
  actualHeldLocalPrecision_supply A.w A.rows A.used A.y A.hy hC

end ActualFirstHeldPhysicalCoordinates
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualFirstHeldPhysicalCoordinates.Q_source
