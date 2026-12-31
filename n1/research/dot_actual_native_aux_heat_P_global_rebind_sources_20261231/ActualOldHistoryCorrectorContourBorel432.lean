import ActualOldHistoryPhysicalPrimitiveMeasurable432
import Mathlib.MeasureTheory.Integral.Prod

/-! Joint actual contour/Fourier primitive. The true free
cell resolvent built from actual cumulative history is a
matrix adjugate/determinant rational function; original
Bands and Ends strip gives continuous nonzero determinant
on the genuine compact contour × real momentum cube.
A measurable totalized kernel outside the cube is harmless
to this restricted inverse Fourier integral. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type}[MeasurableSpace Z]
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (ζ:Z→ℂ)
variable (hKernel:∀i j:ActualCellCompression s.L,
  Measurable (fun p:Z×(Fin 4→ℝ)=>
    if p.2∈physicalMomentumBox then
      actualOldHistoryCellResolvent432 hs s (ζ p.1) (fun μ=>(p.2 μ:ℂ)) i j else 0))

include hKernel in
theorem actualOldHistoryCorrectorFourierJointMeasurable432
    (d:LiftVector)(i j:ActualCellCompression s.L):
    Measurable (fun z=>actualFreeEndFourier
      (actualOldHistoryCellResolvent432 hs s (ζ z)) d i j):=by
  have hphase:Measurable (fun p:Z×(Fin 4→ℝ)=>
    Complex.exp (-Complex.I*(dotLift p.2 d:ℂ))):=by
    apply Complex.continuous_exp.measurable.comp
    apply measurable_const.mul
    apply Complex.continuous_ofReal.measurable.comp
    unfold dotLift
    exact Finset.measurable_sum _ (fun μ _=>
      ((measurable_pi_apply μ).comp measurable_snd).mul measurable_const)
  have hInt:Measurable (fun p:Z×(Fin 4→ℝ)=>
    Complex.exp (-Complex.I*(dotLift p.2 d:ℂ))*
      (if p.2∈physicalMomentumBox then
        actualOldHistoryCellResolvent432 hs s (ζ p.1) (fun μ=>(p.2 μ:ℂ)) i j else 0)):=
    hphase.mul (hKernel i j)
  have he:∀z,(∫p in physicalMomentumBox,Complex.exp (-Complex.I*(dotLift p d:ℂ))*
      actualOldHistoryCellResolvent432 hs s (ζ z) (fun μ=>(p μ:ℂ)) i j)=
    (∫p in physicalMomentumBox,Complex.exp (-Complex.I*(dotLift p d:ℂ))*
      (if p∈physicalMomentumBox then actualOldHistoryCellResolvent432 hs s (ζ z) (fun μ=>(p μ:ℂ)) i j else 0)):=by
    intro z
    apply setIntegral_congr_fun
    · have hb:physicalMomentumBox=⋂ μ:Fin 4,{p:Fin 4→ℝ|p μ∈Set.Icc (-Real.pi) Real.pi}:=by
        ext p; simp [physicalMomentumBox]
      rw [hb]
      exact MeasurableSet.iInter (fun μ=>measurableSet_Icc.preimage (measurable_pi_apply μ))
    · intro p hp; simp [hp]
  unfold actualFreeEndFourier
  simp_rw [he]
  exact measurable_const.mul (hInt.integral_prod_right (ν:=volume.restrict physicalMomentumBox))

variable {N M:ℕ+}{Read:Type}
variable (U:Z→Paper.GaugeField N)(hU:∀e,Measurable (fun z=>U z e))
include hKernel hU in
theorem actualOldHistoryCorrectorPathJointMeasurable432(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)(i j:SpinCompression N M)
    (p:LiftVector)(c d:Fin 3):
    Measurable (fun z=>(actualOldHistoryCellCorrectorBank432 hs s (ζ z) (U z) cut readMap a).coeff i j p c d):=by
  unfold actualOldHistoryCellCorrectorBank432
  dsimp only
  split
  · simp only [Matrix.smul_apply,smul_eq_mul]
    exact ((actualOldHistoryCorrectorFourierJointMeasurable432 hs s ζ hKernel p
      (actualSpinCompressionCellIndex s.L s.positive i)
      (actualSpinCompressionCellIndex s.L s.positive j)).mul measurable_const).mul
      (actualOccupiedTransportAdjointEntry_measurable432 U hU
        (actualSpinCompressionFineSite s.L i)
        (canonicalRoute (actualSpinCompressionLift s.L s.positive i j p)) c d)
  · exact measurable_const

end
end Step17Source.Occupied.Marked
