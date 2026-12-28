import XuGap.OriginalProfileSum

/-!
# Weighted separated sums under a change of gauge
-/

noncomputable section
open Matrix Finset
namespace XuGap

variable {n : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I]
    {f : I → BoxSite n → ℝ} {bad : I → Finset I} (b : PairBoundary) (β : ℝ)

theorem PairBoundary.retained_nonneg (hn : Even n) (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0) (U : BoxGauge n) :
    0 ≤ b.weighted β (retainedValue bad f) U := by
  simp only [weighted,retainedValue,outsidePairs,mul_sum]
  exact sum_nonneg fun i _ => sum_nonneg fun j hj =>
    b.mark_nonneg hn β ⟨hf.positive i,hf.positive j,hs i j (mem_compl.mp hj)⟩ U

theorem PairBoundary.retained_gauge (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0)
    (l : BoxSite n → GaugeSU) (U : BoxGauge n) :
    b.weighted β (retainedValue bad f) (gaugeChange l U) =
    b.weighted β (retainedValue bad f) U := by
  simp only [weighted,retainedValue,outsidePairs,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j hj =>
    b.mark_gauge β ⟨hf.positive i,hf.positive j,hs i j (mem_compl.mp hj)⟩ l U

theorem PairBoundary.faces_gauge (l : BoxSite n → GaugeSU) (U : BoxGauge n) :
    b.faceProduct β (gaugeChange l U) = b.faceProduct β U := by
  cases b
  · exact gaugeDensity_gauge β l U
  · exact magneticDensity_gauge β l U

end XuGap

#print axioms XuGap.PairBoundary.retained_nonneg
#print axioms XuGap.PairBoundary.retained_gauge
#print axioms XuGap.PairBoundary.faces_gauge
