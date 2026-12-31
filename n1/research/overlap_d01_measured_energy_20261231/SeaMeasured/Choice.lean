import SeaMeasured.Total
import SeaMeasured.Physical

/-! Both conventions, signs of the contact and maximizing partitions are inside one majorant. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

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
open SeaChiral
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : Ω → ι → Row r.geometry.n)
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable {t D R H P K η τ a : ℝ}
variable (ht : 0 < t) (hu : t ≤ 1)
def loss (t D η G : ℝ) (z : Ω) :=
  adjusted r U I F t 1 D η z +
    (t*constantBill r U I F t 1 D z + spent r (U z) t * G)

def actualMax (t D : ℝ) (z : Ω) : ENNReal :=
  ⨆ (p : Scan I (U z) t D) (b : ℝ → ℂ) (_ : ∀ c ∈ spectrumRows (U z), ‖b c‖ ≤ 1),
    ENNReal.ofReal (spentTotal r I (F z) (U z) p b)

omit [MeasurableSpace Ω] in
theorem choice (ht : 0 < t) (hu : t ≤ 1) (hd : 0 ≤ D) (hp : 0 < η)
    {G : ℝ} (z : Ω) (hg : (massSq r I (F z)+D)/2 ≤ G) :
    0 ≤ loss r U I F t D η G z ∧ actualMax r U I F t D z ≤
    ENNReal.ofReal (loss r U I F t D η G z) := by
  have a := dominate r U I F ht hu hd hp z
  have g : 0 ≤ G := (div_nonneg (add_nonneg (massSq_nn r I (F z)) hd) (by norm_num : (0:ℝ) ≤ 2)).trans hg
  have x := spent_nn r (U z) ht hu
  refine ⟨add_nonneg a.2.1 (add_nonneg (mul_nonneg ht.le a.1) (mul_nonneg x g)),?_⟩
  refine iSup_le fun p => iSup_le fun b => iSup_le fun q => ENNReal.ofReal_le_ofReal ?_
  apply (total_spend r I (F z) (U z) ht hu p q hg).trans
  have u : travel r I (F z) (U z) p ≤ pathBill r U I F t 1 D η z := by
    rw [pathBill,one_mul,one_mul]
    exact travel_le r I _ _ ht hu hp p
  unfold loss adjusted constantBill effort
  rw [one_mul]
  linarith only [u]

#print axioms XuGap.SeaMeasured.loss
#print axioms XuGap.SeaMeasured.actualMax
#print axioms XuGap.SeaMeasured.choice

end XuGap.SeaMeasured
