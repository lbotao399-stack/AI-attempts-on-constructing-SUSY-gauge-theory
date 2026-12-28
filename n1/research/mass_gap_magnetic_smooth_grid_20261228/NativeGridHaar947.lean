import XuGap.NativeGridCells947
import XuGap.MagneticCoverDescent947
import XuGap.MagneticLandauNormIdentity947
namespace XuGap.NativeGridHaar947
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open XuGap.NativeGridCells947 XuGap.MagneticCoverDescent947 XuGap.MagneticLandauNormIdentity947

def intervalMeasure : Measure ℝ := volume.restrict (Ico (0:ℝ) 1)

theorem unitMeasure_pi : unitMeasure=Measure.pi (fun _:Fin 4=>intervalMeasure) := by
  unfold unitMeasure unitCell intervalMeasure
  rw [volume_pi,Measure.restrict_pi_pi]

/-- Original half-open unit interval sends exactly to the normalized
unit Haar circle, including the boundary-null change from Ioc. -/
theorem interval_to_haar : MeasurePreserving (fun x:ℝ=>(x:UnitAddCircle))
    intervalMeasure AddCircle.haarAddCircle := by
  have h := UnitAddCircle.measurePreserving_mk 0
  change MeasurePreserving (fun x:ℝ=>(x:UnitAddCircle)) (volume.restrict (Ioc 0 (0+1))) volume at h
  rw [zero_add,←Measure.restrict_congr_set (Ico_ae_eq_Ioc : Ico (0:ℝ) 1 =ᵐ[volume] Ioc 0 1)] at h
  rw [AddCircle.volume_eq_smul_haarAddCircle] at h
  simpa [intervalMeasure] using h

/-- The real four-cube measure is sent by the SAME physical chart to
the original product magnetic Haar measure. No factor n or volume
normalization is changed. -/
theorem chart_measurePreserving : MeasurePreserving chart unitMeasure (magMeasure.prod magMeasure) := by
  let ρ := intervalMeasure
  letI : SigmaFinite ρ := by dsimp [ρ,intervalMeasure]; infer_instance
  have h1 := measurePreserving_piCongrLeft (fun _:Fin 2⊕Fin 2=>ρ)
    (finSumFinEquiv (m:=2) (n:=2)).symm
  have h2 := measurePreserving_sumPiEquivProdPi (fun _:Fin 2⊕Fin 2=>ρ)
  have h3 := (measurePreserving_finTwoArrow ρ).prod (measurePreserving_finTwoArrow ρ)
  have h4 := (MeasurePreserving.id ρ).prod interval_to_haar
  have h5 := h4.prod h4
  have hc := h5.comp (h3.comp (h2.comp h1))
  rw [unitMeasure_pi]
  exact hc

end
end XuGap.NativeGridHaar947
#print axioms XuGap.NativeGridHaar947.unitMeasure_pi
#print axioms XuGap.NativeGridHaar947.interval_to_haar
#print axioms XuGap.NativeGridHaar947.chart_measurePreserving
