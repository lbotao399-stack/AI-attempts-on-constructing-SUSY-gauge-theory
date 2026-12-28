import D4Bridge.CurrentBalance

/-! A single metric correction cancels all four signed fluxes. This uses
the same fzStress as the polarized FZ and reality identities. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] (M : PointMultiplet S V τ)

theorem spin_trace_row (S : SpinSlot → SpinSlot → V) (i k a b : Fin 2) :
    spinMetric (i,a) (k,b) • traceCorrection S =
      -(S (i,a) (k,b) - S (i,b) (k,a) - S (k,a) (i,b) + S (k,b) (i,a)) := by
  fin_cases i <;> fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [spinMetric,spinEps,traceCorrection] <;> module

theorem measured_add (κ : ℝ) (u v : SpinSlot) :
    fzStress M κ u v = currentStress M κ u v +
      spinMetric u v • traceCorrection (currentStress M κ) := by
  rfl

theorem current_symmetric (κ : ℝ) (x y : SpinSlot) :
    currentStress M κ x y = currentStress M κ y x := by
  rw [currentStress,currentStress,add_comm]

theorem measured_row (κ : ℝ) (i k a b : Fin 2) :
    let T := fzStress M κ
    M.deriv k b (T (i,a) (i,a)) - M.deriv k a (T (i,a) (i,b)) -
    M.deriv i b (T (i,a) (k,a)) + M.deriv i a (T (i,a) (k,b)) = 0 := by
  dsimp only
  have l (x y z : Fin 2) : spinMetric (x,y) (x,z) = 0 := by simp [spinMetric,spinEps]
  have r (x y z : Fin 2) : spinMetric (x,y) (z,y) = 0 := by simp [spinMetric,spinEps]
  rw [measured_add,measured_add,measured_add,measured_add,
    l,l,r,zero_smul,add_zero,add_zero,add_zero,spin_trace_row,
    current_symmetric M κ (k,a) (i,b),current_symmetric M κ (k,b) (i,a)]
  simp only [map_add,map_sub,map_neg]
  linear_combination (norm := module) fz_balance M κ i k a b

theorem spin_conservation (κ : ℝ) (u : SpinSlot) :
    traceCorrection (fun (x : SpinSlot) y => M.deriv x.1 x.2 (fzStress M κ u y)) = 0 := by
  rcases u with ⟨i,a⟩
  rw [traceCorrection,neg_eq_zero]
  have order {x y z w : V} (h : x - y - z + w = 0) :
      w - z - y + x = 0 ∧ z - w - x + y = 0 ∧ y - x - w + z = 0 := by
    refine ⟨?_,?_,?_⟩
    · exact Eq.trans (by abel) h
    · rw [show z - w - x + y = -(x - y - z + w) by abel,h,neg_zero]
    · rw [show y - x - w + z = -(x - y - z + w) by abel,h,neg_zero]
  fin_cases i <;> fin_cases a
  · exact (order (measured_row M κ 0 1 0 1)).1
  · exact (order (measured_row M κ 0 1 1 0)).2.1
  · exact (order (measured_row M κ 1 0 0 1)).2.2
  · exact measured_row M κ 1 0 1 0

#print axioms XuGap.NativeSchwartz.spin_trace_row
#print axioms XuGap.NativeSchwartz.measured_add
#print axioms XuGap.NativeSchwartz.current_symmetric
#print axioms XuGap.NativeSchwartz.measured_row
#print axioms XuGap.NativeSchwartz.spin_conservation
end XuGap.NativeSchwartz
