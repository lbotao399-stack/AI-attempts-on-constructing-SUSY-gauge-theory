import SeaTranslations.Axes
import SeaTranslations.ReflectedShift

/-! Move the links and their directions by the same coordinate permutation. -/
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
variable {n : ℕ} [NeZero n]

variable (p : Equiv.Perm (Fin 4))

def renameLinks (p : Equiv.Perm (Fin 4)) (U : Config n) : Config n :=
  fun e => U (relabel p e.1,p e.2)

omit [NeZero n] in
theorem rename_integral (f : Config n → ℂ) :
    (∫ U, f (renameLinks p U) ∂linkMeasure n) = ∫ U, f U ∂linkMeasure n :=
  relabel_integral (Equiv.prodCongr (siteAxes p) p) f

theorem rename_shift (U : Config n) (i : Fin 4) :
    (sites (siteAxes p)).actOp (shift U (p i)) = shift (renameLinks p U) i := by
  rw [shift_block,shift_block]
  apply block_change
  · exact Equiv.ext (fun x => (relabel_step p x i).symm)
  intro x
  change shiftFiber U (p i) (relabel p x) = _
  rw [shiftFiber,shiftFiber,axes_seam]
  rfl

theorem rename_face (U : Config n) (x : Site n) (i j : Fin 4) :
    plaquette (renameLinks p U) x i j = plaquette U (relabel p x) (p i) (p j) := by
  simp only [plaquette,renameLinks,relabel_step]

#print axioms XuGap.SeaTranslations.renameLinks
#print axioms XuGap.SeaTranslations.rename_integral
#print axioms XuGap.SeaTranslations.rename_shift
#print axioms XuGap.SeaTranslations.rename_face

end XuGap.SeaTranslations
