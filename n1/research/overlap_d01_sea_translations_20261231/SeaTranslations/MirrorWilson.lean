import SeaTranslations.Symmetry
import SeaTranslations.Haar
import SeaTranslations.Density
import SeaTranslations.MirrorBasis

/-! Reflections preserve the Wilson operator by a linear change of basis. No reversal of the word is required. -/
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

theorem mirror_term (U : Config n) (μ i : Fin 4) :
    (mirror μ).actOp (wilsonLap U i + liftSpin (gammaSpin i) * wilsonDiff U i) =
      wilsonLap (mirrored μ U) i + liftSpin (gammaSpin i) * wilsonDiff (mirrored μ U) i := by
  simp only [wilsonLap,wilsonDiff,map_add,map_sub,BasisMove.act_one,map_mul,map_smul,
    BasisMove.act_star,mirror_spin]
  by_cases e : i = μ
  · subst i
    rw [mirror_parallel,star_star,spin_parallel,add_comm (star _),← neg_sub (shift _ _),
      smul_neg,neg_mul_neg]
  rw [mirror_side U e,spin_orthogonal e]

def reflection (μ : Fin 4) : Symmetry n where
  basis := mirror μ
  move := mirrored μ
  compatible := mirror_charge μ
  law := mirror_integral μ
  density := mirror_density μ
  wilson U := by
    rw [wilsonX,map_add,map_neg,BasisMove.act_one,map_sum,wilsonX]
    exact congrArg (-1 + ·) (Finset.sum_congr rfl fun i _ => mirror_term U μ i)

#print axioms XuGap.SeaTranslations.mirror_term
#print axioms XuGap.SeaTranslations.reflection

end XuGap.SeaTranslations
