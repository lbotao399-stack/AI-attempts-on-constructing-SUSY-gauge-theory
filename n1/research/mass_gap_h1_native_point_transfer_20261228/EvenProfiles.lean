import D4Bridge.ProfileLimit
import XuGap.HookAdjoint

/-! The two fixed multipliers are invariant under reflection and conjugation. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate

theorem reverse_center : centerTest.reverse.test = centerTest.test := by
  ext k
  change conj (centerTest.f (-k)) = centerTest.f k
  change conj ((centerCut (-k):ℝ):ℂ) = ((centerCut k:ℝ):ℂ)
  rw [centerCut.neg,Complex.conj_ofReal]

theorem reverse_ring : centerRing.reverse.test = centerRing.test := by
  ext k
  change conj (centerTest.f (-k) - centerTest.f ((4:ℝ) • (-k))) =
    centerTest.f k - centerTest.f ((4:ℝ) • k)
  rw [smul_neg,map_sub]
  change conj ((centerCut (-k):ℝ):ℂ) - conj ((centerCut (-((4:ℝ) • k)):ℝ):ℂ) =
    ((centerCut k:ℝ):ℂ) - ((centerCut ((4:ℝ) • k):ℝ):ℂ)
  rw [centerCut.neg,centerCut.neg,Complex.conj_ofReal,Complex.conj_ofReal]

#print axioms XuGap.NativeSchwartz.reverse_center
#print axioms XuGap.NativeSchwartz.reverse_ring
end XuGap.NativeSchwartz
