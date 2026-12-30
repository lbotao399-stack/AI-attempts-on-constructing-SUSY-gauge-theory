import SeaTranslations.Flip

/-! First reindex the link starts, then invert precisely the longitudinal links. The product Haar argument also works for arbitrary deterministic subsets of links. -/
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
open ActualMicroscopicRowsU01 ActualU1GaugeAdmissionU01

def mirrorLink (μ : Fin 4) (e : Link n) : Link n :=
  (if e.2 = μ then flipEnd μ e.1 else reverseSite μ e.1,e.2)

theorem mirrorLink_twice (μ : Fin 4) : Function.Involutive (mirrorLink (n:=n) μ) := by
  rintro ⟨x,i⟩
  by_cases h : i = μ
  · subst i
    have p : flipEnd μ (flipEnd μ x) = x := by
      change reverseSite μ (advance (flipEnd μ x) μ) = x
      rw [flip_edge,reverse_twice]
    simp [mirrorLink,p]
  simp [mirrorLink,h,reverse_twice]

def mirrored (μ : Fin 4) (U : Config n) : Config n :=
  fun e => if e.2 = μ then (U (mirrorLink μ e))⁻¹ else U (mirrorLink μ e)

theorem along_link (μ : Fin 4) (U : Config n) (x : Site n) :
    mirrored μ U (x,μ) = (U (flipEnd μ x,μ))⁻¹ := by simp [mirrored,mirrorLink]

theorem cross_link {μ i : Fin 4} (h : i ≠ μ) (U : Config n) (x : Site n) :
    mirrored μ U (x,i) = U (reverseSite μ x,i) := by simp [mirrored,mirrorLink,h]

theorem inversion_haar : MeasurePreserving (Inv.inv : SU2 → SU2) gaugeHaar gaugeHaar := by
  letI : gaugeHaar.IsMulRightInvariant := ⟨fun g => (right_haar g).map_eq⟩
  haveI : IsProbabilityMeasure gaugeHaar.inv :=
    isProbabilityMeasure_map measurable_inv.aemeasurable
  haveI : gaugeHaar.IsInvInvariant := ⟨ActualSU2HaarU01.haar_unique gaugeHaar.inv⟩
  exact Measure.measurePreserving_inv _

#print axioms XuGap.SeaTranslations.mirrorLink
#print axioms XuGap.SeaTranslations.mirrorLink_twice
#print axioms XuGap.SeaTranslations.mirrored
#print axioms XuGap.SeaTranslations.along_link
#print axioms XuGap.SeaTranslations.cross_link
#print axioms XuGap.SeaTranslations.inversion_haar

end XuGap.SeaTranslations
