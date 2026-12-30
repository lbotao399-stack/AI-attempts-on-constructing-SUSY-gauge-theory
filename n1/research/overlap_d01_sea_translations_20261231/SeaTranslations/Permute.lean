import SeaTranslations.Orientation
import SeaTranslations.Slot

/-! Bare permutations of sites can be composed with a spin change of basis. The charge relation is preserved under composition. -/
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
variable {n : ℕ}

def composeMove (a b : BasisMove n) : BasisMove n where
  V := a.V * b.V
  leftU := by rw [star_mul,mul_assoc,← mul_assoc (star a.V),a.leftU,one_mul,b.leftU]
  rightU := by rw [star_mul,mul_assoc,← mul_assoc b.V,b.rightU,one_mul,a.rightU]

theorem composition (a b : BasisMove n) (X : Op n) :
    (composeMove a b).actOp X = a.actOp (b.actOp X) := by
  change (a.V * b.V) * X * star (a.V * b.V) = a.V * (b.V * X * star b.V) * star a.V
  simp only [star_mul,mul_assoc]

theorem compose_charge {a b : BasisMove n} (e : PreservesCharge a) (h : PreservesCharge b) :
    PreservesCharge (composeMove a b) := by
  unfold PreservesCharge at *
  change (star (a.V * b.V))ᵀ * charge = charge * (a.V * b.V)
  rw [star_mul,Matrix.transpose_mul,mul_assoc,h,← mul_assoc,e,mul_assoc]

theorem compose_at {a b : BasisMove n} {j k i : Slot n} (h : At a j k) (e : At b k i) :
    At (composeMove a b) j i := by
  intro u ne
  change (a.V * b.V) j u = 0
  rw [Matrix.mul_apply,Finset.sum_eq_single k]
  · rw [e u ne,mul_zero]
  · intro z _ hz
    rw [h z hz,zero_mul]
  · simp

#print axioms XuGap.SeaTranslations.composeMove
#print axioms XuGap.SeaTranslations.composition
#print axioms XuGap.SeaTranslations.compose_charge
#print axioms XuGap.SeaTranslations.compose_at

end XuGap.SeaTranslations
