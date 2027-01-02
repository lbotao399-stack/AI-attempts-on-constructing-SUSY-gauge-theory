import ActualCorrectedUniformLabelMajorantJan02
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The actual static sSup leaf already used by the master,
not a new sharp-price sibling. Compare each original label's
sup to its genuine common analytic per-label envelope and
then sum the actual weighted row/column in ENNReal. No
interchange of a supremum with a signed aggregate or hidden
summability assumption. Native source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped ENNReal Matrix Matrix.Norms.L2Operator
noncomputable section
variable {I J Read Z:Type}
variable (A:Z→ActualCountableColorPath I J Read)(z0:Z)
variable (iso:∀z,ActualOldColorPathLiftIso432 (A z0) (A z))
variable (weight:∀i j,(A z0).Path i j→ℝ)
variable (hw:∀i j p,0≤weight i j p)
variable (analytic:∀i j,(A z0).Path i j→ℝ)
variable (hAnalytic:∀z i j p,‖(A z).coeff i j ((iso z).shape i j p)‖≤analytic i j p)

/-- The master fixed cW is formed from this literal per-label
sup on the existing base shape. Its actual original physical
path weight is passed unchanged. At ζ=0 or other fixed trial
use the exact corresponding shape/coeff family, not a summed
numerical matrix row. -/
def actualStaticSharpWeightedRowMassJan02(i:I):ℝ≥0∞:=
  ∑'j:J,∑'p:(A z0).Path i j,
    ENNReal.ofReal (weight i j p*actualStaticBlockLabelSupJan02 A z0 iso i j p)

def actualStaticSharpWeightedColMassJan02(j:J):ℝ≥0∞:=
  ∑'i:I,∑'p:(A z0).Path i j,
    ENNReal.ofReal (weight i j p*actualStaticBlockLabelSupJan02 A z0 iso i j p)

theorem actualStaticSharpWeightedRowMassLeJan02(i:I):
    actualStaticSharpWeightedRowMassJan02 A z0 iso weight i≤
      ∑'j:J,∑'p:(A z0).Path i j,ENNReal.ofReal (weight i j p*analytic i j p):=by
  unfold actualStaticSharpWeightedRowMassJan02
  apply ENNReal.tsum_le_tsum
  intro j
  apply ENNReal.tsum_le_tsum
  intro p
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (actualStaticBlockLabelSupUpperJan02 A z0 iso i j p (analytic i j p)
      (fun z=>hAnalytic z i j p)) (hw i j p))

theorem actualStaticSharpWeightedColMassLeJan02(j:J):
    actualStaticSharpWeightedColMassJan02 A z0 iso weight j≤
      ∑'i:I,∑'p:(A z0).Path i j,ENNReal.ofReal (weight i j p*analytic i j p):=by
  unfold actualStaticSharpWeightedColMassJan02
  apply ENNReal.tsum_le_tsum
  intro i
  apply ENNReal.tsum_le_tsum
  intro p
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (actualStaticBlockLabelSupUpperJan02 A z0 iso i j p (analytic i j p)
      (fun z=>hAnalytic z i j p)) (hw i j p))

/-- Both row and column of the actual sup inherit the same
analytic positive sum receipt, e.g. actual compression residual
C delta L^68 or grouped end error C delta L^180. This does NOT
construct that analytic receipt from a compact finite witness. -/
theorem actualStaticSharpWeightedBothCapJan02(B:ℝ≥0∞)
    (hRow:∀i, (∑'j:J,∑'p:(A z0).Path i j,
      ENNReal.ofReal (weight i j p*analytic i j p))≤B)
    (hCol:∀j, (∑'i:I,∑'p:(A z0).Path i j,
      ENNReal.ofReal (weight i j p*analytic i j p))≤B):
    (∀i,actualStaticSharpWeightedRowMassJan02 A z0 iso weight i≤B)∧
    (∀j,actualStaticSharpWeightedColMassJan02 A z0 iso weight j≤B):=by
  exact ⟨fun i=>(actualStaticSharpWeightedRowMassLeJan02 A z0 iso weight hw analytic hAnalytic i).trans (hRow i),
    fun j=>(actualStaticSharpWeightedColMassLeJan02 A z0 iso weight hw analytic hAnalytic j).trans (hCol j)⟩

section Scalar
variable {Label:Type}(v:Label→Z→ℝ)(w:Label→ℝ)
variable (hW:∀l,0≤w l)
variable (bound:Label→ℝ)(hBound:∀l z,v l z≤bound l)

/-- Exact same positive post D/SL grade price static sSup
at the requested original radial marker, not a sum of already
signed physical blocks. -/
theorem actualStaticSharpScalarWeightedMassLeJan02(zBase:Z):
    (∑'l:Label,ENNReal.ofReal (w l*actualStaticRealLabelSupJan02 (v l)))≤
      ∑'l:Label,ENNReal.ofReal (w l*bound l):=by
  apply ENNReal.tsum_le_tsum
  intro l
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (actualStaticRealLabelSupUpperJan02 (v l) zBase (bound l) (hBound l)) (hW l))

end Scalar
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualStaticSharpWeightedBothCapJan02
#print axioms Step17Source.Occupied.Marked.actualStaticSharpScalarWeightedMassLeJan02
