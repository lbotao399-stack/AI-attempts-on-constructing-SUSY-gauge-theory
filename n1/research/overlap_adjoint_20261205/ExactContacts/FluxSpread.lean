import ExactContacts.FluxProjection
import ExactContacts.TraceOutside

/-! # Translate the entire weighted zero-mode spread without selecting eigenvectors -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

variable (b : Geometry) (d : Fin 4 → ℤ) (β r : ℝ) (A : Config b.n)

theorem traceOutside_move (x : Site b.n) :
    traceOutside β r x (move d A) = traceOutside β r (shiftSite d x) A := by
  unfold traceOutside
  conv_rhs => rw [← Equiv.sum_comp (shiftSite d)]
  simp only [trace_move b, radius_translation]

theorem spread_move : Marked.spreadDensity β r (move d A) = Marked.spreadDensity β r A := by
  unfold Marked.spreadDensity
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun x _ => ?_
    have h := Finset.inf'_le (s:=Finset.univ) (fun y => traceOutside β r y (move d A))
      (Finset.mem_univ ((shiftSite d).symm x))
    rwa [traceOutside_move b,Equiv.apply_symm_apply] at h
  refine Finset.le_inf' _ _ fun x _ => ?_
  simp only [traceOutside_move b]
  exact Finset.inf'_le _ (Finset.mem_univ _)

theorem tail_move : tailDensity β r (move d A) = tailDensity β r A := by
  unfold tailDensity
  conv_rhs => rw [← Equiv.sum_comp (shiftSite d)]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (shiftSite d)]
  simp only [edge_move b.even, radius_translation]

end ExactContacts.FluxShift
