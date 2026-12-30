import SeaChiral.Joint

/-! Uniform bounds, before any draw-dependent choice of height tests or partitions. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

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
open SeaLocal
open SeaIsotropy
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (σ : ι → ℝ) (F : Ω → ι → Row r.geometry.n)
variable {t a R : ℝ} {M : ι → ℝ} {b : ℂ}
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable (h : Inputs r μ U I σ F t a R M b)

theorem split_nonneg {d H D k : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ H)
    (hD : 0 ≤ D) (hk : 0 < k) : 0 ≤ splitBound d H D k := by
  unfold splitBound
  positivity

include h

theorem uniform {D η : ℝ} (hd : 0 ≤ D) (hp : 0 < η) (w : Ω) :
    0 ≤ constantBill r U I F t a D w ∧ 0 ≤ adjusted r U I F t a D η w ∧
    ∀ p : Scan I (U w) t (a*D),
      amount r I (F w) (U w) p ≤ constantBill r U I F t a D w ∧
      travel r I (F w) (U w) p ≤ adjusted r U I F t a D η w ∧
      tunedTravel r I (F w) (U w) p ≤ adjusted r U I F t a D η w := by
  have v := effort_nonneg r μ U I σ F h w
  have u := mul_nonneg h.mesh.le hd
  have x : 0 ≤ constantBill r U I F t a D w :=
    split_nonneg (density_nn r (U w) h.active h.unit) v u h.mesh
  have y : 0 ≤ pathBill r U I F t a D η w :=
    mul_nonneg (by norm_num) (split_nonneg (sub_nonneg.mpr
      (baseline r (U w) h.active h.unit)) v u (mul_pos h.mesh hp))
  have z := mul_nonneg (fraction_range r le_rfl h.active.le h.unit).1 x
  refine ⟨x,add_nonneg y z,fun p =>
    ⟨amount_le r I (F w) (U w) h.active h.unit h.mesh p,?_⟩⟩
  have g := travel_le r I (F w) (U w) h.active h.unit (mul_pos h.mesh hp) p
  exact ⟨g.trans (le_add_of_nonneg_right z),
    (comparison r I (F w) (U w) h.active h.unit h.mesh p).trans
      (add_le_add g le_rfl)⟩

#print axioms XuGap.SeaChiral.split_nonneg
#print axioms XuGap.SeaChiral.uniform

end XuGap.SeaChiral
