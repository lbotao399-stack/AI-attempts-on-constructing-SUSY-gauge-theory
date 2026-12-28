import XuGap.JointSpectrum
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.CompactlySupported
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
open CompactlySupported CompactlySupportedContinuousMap
namespace XuGap

def actualClip (K : ℝ) (z : ℂ) : ℂ := (K/max K ‖z‖ : ℝ) • z

theorem actualClip_zero (K : ℝ) : actualClip K 0 = 0 := by simp [actualClip]

theorem actualClip_continuous (K : ℝ) (hK : 0 < K) : Continuous (actualClip K) := by
  unfold actualClip
  exact (continuous_const.div (continuous_const.max continuous_norm)
    (fun z => ne_of_gt (hK.trans_le (le_max_left K ‖z‖)))).smul continuous_id

theorem actualClip_bound (K : ℝ) (hK : 0 < K) (z : ℂ) : ‖actualClip K z‖ ≤ K := by
  unfold actualClip
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (hK.trans_le (le_max_left _ _))).2
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hK.le

theorem actualClip_id (K : ℝ) (hK : 0 < K) (z : ℂ) (hz : ‖z‖ ≤ K) :
    actualClip K z = z := by
  simp [actualClip,max_eq_left hz,div_self hK.ne']

theorem actualClip_error (K : ℝ) (hK : 0 < K) (z w : ℂ) (hw : ‖w‖ ≤ K) :
    ‖actualClip K z-w‖ ≤ 2*‖z-w‖ := by
  by_cases hz : ‖z‖ ≤ K
  · rw [actualClip_id K hK z hz]
    linarith [norm_nonneg (z-w)]
  · have hzn : 0 < ‖z‖ := hK.trans_le (le_of_lt (lt_of_not_ge hz))
    have hdiff : ‖actualClip K z-z‖ = ‖z‖-K := by
      unfold actualClip
      rw [max_eq_right (le_of_lt (lt_of_not_ge hz))]
      have he : (K/‖z‖:ℝ) • z-z = ((K/‖z‖:ℝ)-1) • z := by rw [sub_smul,one_smul]
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonpos]
      · field_simp [hzn.ne']
      · exact sub_nonpos.mpr ((div_le_one hzn).2 (le_of_lt (lt_of_not_ge hz)))
    calc
      _ = ‖(actualClip K z-z)+(z-w)‖ := by congr 1; ring
      _ ≤ ‖actualClip K z-z‖+‖z-w‖ := norm_add_le _ _
      _ ≤ 2*‖z-w‖ := by
        rw [hdiff]
        linarith [norm_sub_norm_le z w]

def compactClip (K : ℝ) (hK : 0 < K) (g : C_c(FourMomentum,ℂ)) :
    C_c(FourMomentum,ℂ) where
  toContinuousMap := ⟨fun p => actualClip K (g p), (actualClip_continuous K hK).comp (map_continuous g)⟩
  hasCompactSupport' := by
    apply g.hasCompactSupport.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro p hp
    apply subset_closure
    change actualClip K (g p) ≠ 0 at hp
    exact fun h => hp (by rw [h,actualClip_zero])

#print axioms XuGap.actualClip_zero
#print axioms XuGap.actualClip_continuous
#print axioms XuGap.actualClip_bound
#print axioms XuGap.actualClip_id
#print axioms XuGap.actualClip_error
end XuGap
