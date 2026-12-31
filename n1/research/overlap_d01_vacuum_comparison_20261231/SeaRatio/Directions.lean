import SeaRatio.Response

/-! Orthogonality of Wilson directions at the original lattice spacing. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open ActualU1WilsonGapAlgebraU01.WilsonFrame
variable {n : ℕ} [NeZero n] (hn : 2 ≤ n) (U : Config n)

def direction (μ : Fin 4) : Op n := (actualWilsonFrame U).inc μ - 1

theorem unit_direction (μ : Fin 4) :
    star (direction U μ) * direction U μ = 1 := by
  rw [direction,star_sub,star_one,sub_mul,mul_sub,self_inc]
  simp only [mul_one,one_mul]
  abel

theorem directional_entry (μ : Fin 4) (i j : Slot n) (h : ¬ Adjacent i.1 j.1 μ) :
    direction U μ i j = 0 := by
  have a : direction U μ = -((1/2:ℂ) • (shift U μ + star (shift U μ))) +
      (1/2:ℂ) • hop U μ := by
    change (1 - (1/2:ℂ) • (shift U μ + star (shift U μ)) +
      liftSpin (gammaSpin μ) * ((1/2:ℂ) • (shift U μ - star (shift U μ)))) - 1 = _
    rw [mul_smul_comm,hop]
    abel
  have f : j.1 ≠ advance i.1 μ := fun t => h (.inl t)
  have b : i.1 ≠ advance j.1 μ := fun t => h (.inr t)
  rw [a, Matrix.add_apply,Matrix.smul_apply,outside_axis U μ i j h]
  simp [Matrix.star_apply,shift,f,b]

include hn in
theorem direction_zero (μ : Fin 4) (i : Slot n) : direction U μ i i = 0 :=
  directional_entry U μ i i (by simp [Adjacent,edge_open hn])

theorem wilson_decomposition : wilsonX U = (3:ℂ) • (1 : Op n) + ∑ μ, direction U μ := by
  change -1 + ∑ μ, (actualWilsonFrame U).inc μ = _
  rw [show (∑ μ, direction U μ) = (∑ μ, (actualWilsonFrame U).inc μ) - 4 • (1 : Op n)
       by simp [direction,Finset.sum_sub_distrib]]
  module

#print axioms XuGap.SeaRatio.direction
#print axioms XuGap.SeaRatio.unit_direction
#print axioms XuGap.SeaRatio.directional_entry
#print axioms XuGap.SeaRatio.direction_zero
#print axioms XuGap.SeaRatio.wilson_decomposition

end XuGap.SeaRatio
