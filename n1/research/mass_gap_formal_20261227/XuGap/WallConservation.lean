import XuGap.StressWindow

/-!
# Conservation removes every compact purely temporal correction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
variable {h : ℝ → ℝ} {r R : ℝ}

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
    {K : Set Momentum} (B : RaisedStress M K)

theorem RaisedStress.time_zero (hr : 0 < R) (hs : apart (hookShell R) K)
    (j : HookIdx) {w : HookFn} (hw : InStrip R w) (h : ∀ i, i ≠ 0 → hookD i w = 0) :
    B.T j 0 (hookChi R * hookD 0 w) = 0 := by
  have e (i : HookIdx) := (B.locality j i).parts hr hs hw i
  have hc := B.conserve j _ (hookChi_compact hr hw)
  simp only [e] at hc
  rw [Finset.sum_eq_single (0 : HookIdx)] at hc
  · exact hc
  · intro k _ hk
    rw [h k hk,mul_zero,map_zero]
  · simp

#print axioms XuGap.RaisedStress.time_zero

end XuGap
