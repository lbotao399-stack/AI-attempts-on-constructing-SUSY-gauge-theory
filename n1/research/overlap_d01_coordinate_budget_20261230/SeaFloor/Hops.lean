import SeaFloor.Defect

/-! Exact contribution of each axis after cancelling the scalar Wilson terms. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames
variable {n : ℕ} [NeZero n]

open ActualU1WilsonGapAlgebraU01.WilsonFrame

def hop (U : Config n) (μ : Fin 4) : Op n :=
  liftSpin (gammaSpin μ) * (shift U μ - star (shift U μ))

theorem hop_eq (U : Config n) (μ : Fin 4) :
    (actualWilsonFrame U).inc μ - star ((actualWilsonFrame U).inc μ) = hop U μ := by
  let W := actualWilsonFrame U
  rw [star_inc,inc,hop]
  change W.lap μ + W.gamma μ * ((1/2:ℂ) • (W.T μ - star (W.T μ))) -
    (W.lap μ - W.gamma μ * ((1/2:ℂ) • (W.T μ - star (W.T μ)))) =
    W.gamma μ * (W.T μ - star (W.T μ))
  rw [mul_smul_comm]
  module

theorem defect_literal (U : Config n) :
    defect U = wilsonX U - star (wilsonX U) := by
  let W := actualWilsonFrame U
  change W.chir * (W.chir * W.H0) - W.chir * W.H0 * W.chir = W.H0 - star W.H0
  rw [← mul_assoc,W.chirSq,one_mul,← W.star_H0,mul_assoc,W.chirSq,mul_one]

theorem defect_sum (U : Config n) : defect U = ∑ μ : Fin 4, hop U μ := by
  rw [defect_literal]
  change (actualWilsonFrame U).H0 - star ((actualWilsonFrame U).H0) = _
  simp only [H0,star_add,star_sum,star_neg,star_one,← hop_eq,Finset.sum_sub_distrib]
  abel

#print axioms XuGap.SeaFloor.hop
#print axioms XuGap.SeaFloor.hop_eq
#print axioms XuGap.SeaFloor.defect_literal
#print axioms XuGap.SeaFloor.defect_sum

end XuGap.SeaFloor
