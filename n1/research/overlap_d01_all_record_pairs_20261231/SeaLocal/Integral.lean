import SeaLocal.Dual

/-! Integrate the two absolute variations. The weight is held at a positive comparison mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
open SeaRatio
open SeaMoment
variable (r : FixedRegulator) (j k : Slot r.geometry.n)
variable {x t y : ℝ} (ht : 0 < t) (hu : t ≤ 1)

def fullWeight (x t : ℝ) := ∫ U, weightedTV r j k x t U ∂linkMeasure r.geometry.n
def fullChange (x t : ℝ) := ∫ U, differenceTV r j k x t U ∂linkMeasure r.geometry.n
def response (x : ℝ) (q : Spectator (bare r)) :=
  ∫ U, read r j k x q U ∂linkMeasure r.geometry.n

theorem difference_integrable (x t : ℝ) :
    Integrable (differenceTV r j k x t) (linkMeasure r.geometry.n) := by
  obtain ⟨hm,hb⟩ := select_ok r j k x t
  have e := read_integrable r j k hm (fun z => (hb z).le)
  convert ((e t).sub (e x)).re using 1
  funext U
  exact (congrArg Complex.re (select_exact r j k x t U)).symm

theorem fullChange_nn (x t : ℝ) : 0 ≤ fullChange r j k x t :=
  integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))

theorem fullWeight_nn (x t : ℝ) : 0 ≤ fullWeight r j k x t :=
  integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (weight_nonneg _ _) (norm_nonneg _)))

theorem change_read (x t : ℝ) :
    response r j k t (selectChange r j k x t) - response r j k x (selectChange r j k x t) =
    (fullChange r j k x t : ℂ) := by
  obtain ⟨hm,hb⟩ := select_ok r j k x t
  have e := read_integrable r j k hm (fun z => (hb z).le)
  rw [response,response,← integral_sub (e t) (e x),fullChange,← integral_complex_ofReal]
  simp only [select_exact]

include ht hu in
theorem weight_integrable (x : ℝ) :
    Integrable (weightedTV r j k x t) (linkMeasure r.geometry.n) := by
  obtain ⟨hm,hb⟩ := saturate_ok r j k x t
  have e := read_integrable r j k hm (fun z => (hb z).le.trans (weight_bound ht hu z.2)) x
  convert e.re using 1
  funext U
  exact (congrArg Complex.re (saturate_exact r j k x t U)).symm

theorem weight_read (x t : ℝ) :
    response r j k x (saturate r j k x t) = (fullWeight r j k x t : ℂ) := by
  rw [response,fullWeight,← integral_complex_ofReal]
  simp only [saturate_exact]

#print axioms XuGap.SeaLocal.fullWeight
#print axioms XuGap.SeaLocal.fullChange
#print axioms XuGap.SeaLocal.response
#print axioms XuGap.SeaLocal.difference_integrable
#print axioms XuGap.SeaLocal.fullChange_nn
#print axioms XuGap.SeaLocal.fullWeight_nn
#print axioms XuGap.SeaLocal.change_read
#print axioms XuGap.SeaLocal.weight_integrable
#print axioms XuGap.SeaLocal.weight_read

end XuGap.SeaLocal
