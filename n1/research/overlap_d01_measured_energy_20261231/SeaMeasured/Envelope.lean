import SeaMeasured.Widths
import SeaMeasured.Local

/-! A common envelope on the full product of independent mass partitions. -/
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
include ht hu

omit [MeasurableSpace Ω] in
theorem effort_nn (w : Ω) : 0 ≤ effort r U I F t w :=
  Finset.sum_nonneg fun i _ => SeaChiral.cost_nonneg r U ht hu (f:=fun z => F z i) w

omit [MeasurableSpace Ω] in
theorem dominate (hd : 0 ≤ D) (hp : 0 < η) (w : Ω) :
    0 ≤ constantBill r U I F t 1 D w ∧ 0 ≤ adjusted r U I F t 1 D η w ∧
    ∀ p : Scan I (U w) t D,
      SeaChiral.amount r I (F w) (U w) p ≤ constantBill r U I F t 1 D w ∧
      travel r I (F w) (U w) p ≤ adjusted r U I F t 1 D η w ∧
      tunedTravel r I (F w) (U w) p ≤ adjusted r U I F t 1 D η w := by
  have v := effort_nn r U I F ht hu w
  have x : 0 ≤ constantBill r U I F t 1 D w :=
    split_nonneg (density_nn r _ ht hu) v (mul_nonneg one_pos.le hd) one_pos
  have y : 0 ≤ pathBill r U I F t 1 D η w :=
    mul_nonneg (by norm_num) (split_nonneg (sub_nonneg.mpr (baseline r _ ht hu)) v
      (mul_nonneg one_pos.le hd) (mul_pos one_pos hp))
  have z := mul_nonneg (fraction_range r le_rfl ht.le hu).1 x
  refine ⟨x,add_nonneg y z,fun p => ?_⟩
  have a : SeaChiral.amount r I (F w) (U w) p ≤ constantBill r U I F t 1 D w := by
    rw [constantBill,one_mul]
    exact amount_le r I _ _ ht hu one_pos p
  have b : travel r I (F w) (U w) p ≤ pathBill r U I F t 1 D η w := by
    rw [pathBill,one_mul,one_mul]
    exact travel_le r I _ _ ht hu hp p
  refine ⟨a,b.trans (le_add_of_nonneg_right z),?_⟩
  apply (comparison r I (F w) (U w) ht hu one_pos p).trans
  rw [adjusted,constantBill,one_mul]
  exact add_le_add b le_rfl

#print axioms XuGap.SeaMeasured.effort_nn
#print axioms XuGap.SeaMeasured.dominate

end XuGap.SeaMeasured
