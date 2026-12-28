import D4Bridge.SixthRing

/-! The quotient used for six integrations by parts costs one fixed
kernel norm. The larger annulus contains the support of the original one. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000


def ringGuard : CompactTransfer where
  f k := centerTest.f ((1/2:ℝ) • k) - centerTest.f ((8:ℝ) • k)
  smooth := (centerTest.smooth.comp (contDiff_const.smul contDiff_id)).sub
    (centerTest.smooth.comp (contDiff_const.smul contDiff_id))
  compact := by
    simp only [sub_eq_add_neg]
    exact (centerTest.compact.comp_smul (by norm_num : (1/2:ℝ) ≠ 0)).add
      ((centerTest.compact.comp_smul (by norm_num : (8:ℝ) ≠ 0)).comp_left
        (g := Neg.neg) neg_zero)

theorem guard_zero : 0 ∉ tsupport ringGuard.f := by
  intro h
  obtain ⟨k,hk,hd⟩ := Metric.mem_closure_iff.mp h (1/2) (by norm_num)
  rw [dist_zero_left] at hd
  apply hk
  change centerTest.f ((1/2:ℝ) • k) - centerTest.f ((8:ℝ) • k) = 0
  rw [centerTest_one,centerTest_one,sub_self] <;>
    rw [_root_.norm_smul,Real.norm_of_nonneg (by norm_num)] <;> linarith

theorem guard_one {k : Momentum} (hk : centerRing.f k ≠ 0) : ringGuard.f k = 1 := by
  have high := centerRing_bound hk
  have low : 1 < ‖k‖ := by
    by_contra! h
    apply hk
    change centerTest.f k - centerTest.f ((4:ℝ) • k) = 0
    rw [centerTest_one (by linarith : ‖k‖ ≤ 4),centerTest_one,sub_self]
    rw [_root_.norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (4:ℝ))]
    linarith
  change centerTest.f ((1/2:ℝ) • k) - centerTest.f ((8:ℝ) • k) = 1
  rw [centerTest_one,centerTest_zero,sub_zero] <;>
    rw [_root_.norm_smul,Real.norm_of_nonneg (by norm_num)] <;> linarith

def ringInverse : CompactTransfer where
  f k := ringGuard.f k * (sixSymbol k:ℂ)⁻¹
  compact := ringGuard.compact.mul_right
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases h : k = 0
    · subst k
      have ht := (isClosed_tsupport ringGuard.f).isOpen_compl.mem_nhds guard_zero
      refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [ht] with y hy
      rw [image_eq_zero_of_nmem_tsupport hy,zero_mul]
    · have hn : (sixSymbol k:ℂ) ≠ 0 := by exact_mod_cast (six_pos h).ne'
      exact ringGuard.smooth.contDiffAt.mul
        ((Complex.ofRealCLM.contDiff.comp six_smooth).contDiffAt.inv hn)

theorem ring_quotient (k : Momentum) :
    ringInverse.test k * centerRing.test k = dividedRing.test k := by
  change ringGuard.f k * _ * centerRing.f k = centerRing.f k * (sixSymbol k:ℂ)⁻¹
  by_cases h : centerRing.f k = 0
  · rw [h,mul_zero,zero_mul]
  · rw [guard_one h,one_mul,mul_comm]

#print axioms XuGap.NativeSchwartz.ringGuard
#print axioms XuGap.NativeSchwartz.guard_zero
#print axioms XuGap.NativeSchwartz.guard_one
#print axioms XuGap.NativeSchwartz.ringInverse
#print axioms XuGap.NativeSchwartz.ring_quotient
end XuGap.NativeSchwartz
