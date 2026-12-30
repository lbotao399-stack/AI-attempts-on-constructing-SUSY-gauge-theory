import SeaTranslations.Series
import SeaTranslations.Orientation

/-! Exact symmetries of the finite link ensemble. The matrix relation only concerns the Wilson operator. -/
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

structure Symmetry (n : ℕ) [NeZero n] where
  basis : BasisMove n
  move : Config n → Config n
  compatible : PreservesCharge basis
  law : ∀ f : Config n → ℂ, (∫ U, f (move U) ∂linkMeasure n) = ∫ U, f U ∂linkMeasure n
  density : ∀ (U : Config n) (β : ℝ), gaugeDensity β (move U) = gaugeDensity β U
  wilson : ∀ U, basis.actOp (wilsonX U) = wilsonX (move U)

variable (g : Symmetry n) {U : Config n} {β m : ℝ}

theorem active_move (h : Active β U m) : Active β (g.move U) m :=
  ⟨by rw [g.density]; exact h.1,h.2⟩

theorem inverse_move (h : Active β U m) :
    g.basis.actOp (raw U m) = raw (g.move U) m := by
  calc
    _ = g.basis.actOp (raw U m) * (massive (g.move U) m * raw (g.move U) m) := by
      rw [right_inverse (active_move g h),mul_one]
    _ = _ := by
      rw [← mul_assoc,← massive_move _ (g.wilson U),← map_mul,left_inverse h,
        g.basis.act_one,one_mul]

theorem center_move (h : Active β U m) :
    g.basis.actOp (center U m) = center (g.move U) m := by
  rw [center,map_mul,map_sub,g.basis.act_one,overlap_move _ (g.wilson U),inverse_move g h]
  rfl

theorem sea_move (s : ActualU1ResidualStage) (a : Symmetry s.reference.geometry.n)
    (U : Field s) : sea s (a.move U) = sea s U := by
  unfold sea
  rw [a.density,vacuum_move s.reference.geometry a.compatible (massive_move _ (a.wilson U) _)]

#print axioms XuGap.SeaTranslations.Symmetry
#print axioms XuGap.SeaTranslations.active_move
#print axioms XuGap.SeaTranslations.inverse_move
#print axioms XuGap.SeaTranslations.center_move
#print axioms XuGap.SeaTranslations.sea_move

end XuGap.SeaTranslations
