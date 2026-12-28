import XuGap.FullMajorana
import XuGap.ChargeSquare
import XuGap.OverlapContinuity

/-!
# The charge-preserving congruence at every positive interpolation mass

The interpolation is used only on [0,1]. The estimate is uniform
in all links in the closed region. The endpoint at zero will be
obtained from continuous undivided polynomials.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {U : BoxGauge n} {m β : ℝ}

theorem massiveOverlap_disp (U : BoxGauge n) (m : ℝ) :
    massiveOverlap U m - 1 =
      ((1-m)/2 : ℝ) • ((physicalFrame U).polarStep - 1) := by
  rw [massiveOverlap, physicalOverlap, SpinTransport.halfOverlap]
  module

theorem massiveOverlap_bound (hU : U ∈ gaugeRegion n β) (hm : m ≤ 1) :
    ‖massiveOverlap U m - 1‖ ≤ 1 - m := by
  have hu := (physicalFrame U).polar_unitary (physical_kernel_gap hU)
  rw [massiveOverlap_disp, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ (1-m)/2),
    norm_sub_rev]
  calc
    _ ≤ (1-m)/2 * 2 :=
      mul_le_mul_of_nonneg_left (unitary_increment_norm hu) (by linarith)
    _ = _ := by ring

theorem massiveOverlap_congruence (hU : U ∈ gaugeRegion n β) (hm : m ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ R : CBlock (FullSlot n), R.det ≠ 0 ∧ R * R = massiveOverlap U m ∧
      Rᵀ * chargeForm n * R = majoranaMatrix U m :=
  charge_congruence_root
    ((massiveOverlap_bound hU hm.2).trans_lt (sub_lt_self _ hm.1)) (massiveOverlap_charge _ _)

theorem massiveOverlap_regular (hU : U ∈ gaugeRegion n β) (hm : m ∈ Set.Ioc (0 : ℝ) 1) :
    (massiveOverlap U m).det ≠ 0 := by
  obtain ⟨R,hR,h,_⟩ := massiveOverlap_congruence hU hm
  rw [← h, det_mul]
  exact mul_ne_zero hR hR

theorem massiveOverlap_continuous :
    Continuous (fun p : BoxGauge n × ℝ => massiveOverlap p.1 p.2) :=
  (continuous_snd.smul continuous_const).add
    ((continuous_const.sub continuous_snd).smul (physicalOverlap_continuous.comp continuous_fst))

theorem majoranaMatrix_continuous :
    Continuous (fun p : BoxGauge n × ℝ => majoranaMatrix p.1 p.2) :=
  continuous_const.mul massiveOverlap_continuous

end XuGap

#print axioms XuGap.massiveOverlap_disp
#print axioms XuGap.massiveOverlap_bound
#print axioms XuGap.massiveOverlap_congruence
#print axioms XuGap.massiveOverlap_regular
#print axioms XuGap.massiveOverlap_continuous
#print axioms XuGap.majoranaMatrix_continuous
