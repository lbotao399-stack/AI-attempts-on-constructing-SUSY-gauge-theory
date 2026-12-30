import SeaTranslations.Symmetry
import SeaTranslations.Slot

/-! Read a moving matrix row against the coordinate at its base point. This comparison keeps the original complex value and the original vacuum divisor. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

def diagRead (s : ActualU1ResidualStage) (B : Field s → Op s.reference.geometry.n)
    (j : Slot s.reference.geometry.n) : ℂ :=
  (∫ U, (sea s U : ℂ) * (B U * center U s.mass) j j ∂links s) / s.Z

theorem diagRead_eq (B : Field s → Op s.reference.geometry.n) (j : Slot s.reference.geometry.n) :
    diagRead s B j = mixed s (fun U => B U j) (readRow s j) := by
  simp only [diagRead,mixed,weight,readRow,read_pair]

include hs in
theorem diag_exchange (g : Symmetry s.reference.geometry.n)
    (B C : Field s → Op s.reference.geometry.n)
    {j k : Slot s.reference.geometry.n} (e : At g.basis j k)
    (p : ∀ U, g.basis.actOp (B U) = C (g.move U)) :
    diagRead s C j = diagRead s B k := by
  unfold diagRead links
  rw [← g.law (fun U => (sea s U : ℂ) * (C U * center U s.mass) j j)]
  apply congrArg (· / s.Z)
  apply integral_congr_ae
  filter_upwards with U
  rw [sea_move]
  by_cases h : sea s U = 0
  · simp [h]
  rw [← center_move g (sea_active s hs h),← p,← map_mul,move_diagonal e]

#print axioms XuGap.SeaTranslations.diagRead
#print axioms XuGap.SeaTranslations.diagRead_eq
#print axioms XuGap.SeaTranslations.diag_exchange

end XuGap.SeaTranslations
