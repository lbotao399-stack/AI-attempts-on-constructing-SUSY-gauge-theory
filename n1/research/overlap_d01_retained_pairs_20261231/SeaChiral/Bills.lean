import SeaChiral.Account

/-! Integrable functions dominating every pointwise test. Constants use squared row sizes in units of the mesh. -/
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

def constantBill (t a D : ℝ) (w : Ω) :=
  splitBound (density r t (U w)) (effort r U I F t w) (a*D) a

def pathBill (t a D η : ℝ) (w : Ω) :=
  2 * splitBound (density r t (U w) - density r 0 (U w))
    (effort r U I F t w) (a*D) (a*η)

variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable (h : Inputs r μ U I σ F t a R M b)
include law h

theorem constant_integral (D : ℝ) :
    Integrable (constantBill r U I F t a D) μ ∧
    (∫ w, constantBill r U I F t a D w ∂μ) ≤
       (D/2 + ∑ i ∈ I, M i) * SeaZero.volume r t := by
  have p := paid r μ U I σ F h _ (pulled_finite r μ U law t) (D:=D) one_pos
  rw [pulled_mass r μ U law] at p
  simpa only [mul_one,one_mul,add_mul] using p

theorem path_integral (D : ℝ) {η : ℝ} (hp : 0 < η) :
    Integrable (pathBill r U I F t a D η) μ ∧
    (∫ w, pathBill r U I F t a D η w ∂μ) ≤
      D/η * (SeaZero.volume r t - SeaZero.volume r 0) +
        (2*η * ∑ i ∈ I, M i) * SeaZero.volume r t := by
  obtain ⟨j,l⟩ := paid r μ U I σ F h _
    ((pulled_finite r μ U law t).sub (pulled_finite r μ U law 0)) (D:=D) hp
  refine ⟨j.const_mul 2,?_⟩
  unfold pathBill
  rw [integral_const_mul]
  simp only [Pi.sub_apply] at l
  rw [pulled_change r μ U law] at l
  apply le_trans (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2))
  exact le_of_eq (by ring)

#print axioms XuGap.SeaChiral.constantBill
#print axioms XuGap.SeaChiral.pathBill
#print axioms XuGap.SeaChiral.constant_integral
#print axioms XuGap.SeaChiral.path_integral

end XuGap.SeaChiral
