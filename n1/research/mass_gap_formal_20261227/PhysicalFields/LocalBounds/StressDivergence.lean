import LocalBounds.StressFlux
import LocalBounds.StressTrace
/-! The spin metric cancels exactly the divergence computed above. -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000

variable {H V τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} [AddCommGroup V] [Module ℂ V]
    (M : PointMultiplet S V τ)

def Compose.measuredTensor (κ : ℝ) :=
  D1.fzTensor M κ (StressTrace.shift (D1.fzTensor M κ 0))

theorem Compose.spin_trace_row (S : D1.Vec → D1.Vec → V) (i k a b : Fin 2) :
    D1.g (i,a) (k,b) • StressTrace.shift S =
      -(S (i,a) (k,b) - S (i,b) (k,a) - S (k,a) (i,b) + S (k,b) (i,a)) := by
  fin_cases i <;> fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [D1.g,D1.eps,StressTrace.shift] <;> module

theorem Compose.measured_add (κ : ℝ) (u v : D1.Vec) :
    measuredTensor M κ u v = D1.fzTensor M κ 0 u v +
      D1.g u v • StressTrace.shift (D1.fzTensor M κ 0) := by
  simp only [measuredTensor,D1.fzTensor,smul_zero,add_zero]

theorem Compose.measured_row (κ : ℝ) (i k a b : Fin 2) :
    let T := measuredTensor M κ
    M.deriv k b (T (i,a) (i,a)) - M.deriv k a (T (i,a) (i,b)) -
    M.deriv i b (T (i,a) (k,a)) + M.deriv i a (T (i,a) (k,b)) = 0 := by
  dsimp only
  have l (x y z : Fin 2) : D1.g (x,y) (x,z) = 0 := by simp [D1.g,D1.eps]
  have r (x y z : Fin 2) : D1.g (x,y) (z,y) = 0 := by simp [D1.g,D1.eps]
  rw [measured_add,measured_add,measured_add,measured_add,
    l,l,r,zero_smul,add_zero,add_zero,add_zero,spin_trace_row,
    D1.fz_symmetric M κ 0 (k,a) (i,b),D1.fz_symmetric M κ 0 (k,b) (i,a)]
  simp only [map_add,map_sub,map_neg]
  linear_combination (norm := module) fz_balance M κ i k a b

theorem Compose.spin_conservation (κ : ℝ) (u : D1.Vec) :
    StressTrace.shift (fun x y => D1.d M x (measuredTensor M κ u y)) = 0 := by
  rcases u with ⟨i,a⟩
  rw [StressTrace.shift,neg_eq_zero]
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

#print axioms XuGap.Compose.spin_trace_row
#print axioms XuGap.Compose.measured_add
#print axioms XuGap.Compose.measured_row
#print axioms XuGap.Compose.spin_conservation
end XuGap
