import XuGap.FrameResidual

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Extension by a quaternionic pair

The real structure maps the orthogonal complement of a paired
span to itself. Each nonzero residual therefore supplies two rows.
-/

variable {n : ℕ} {P : Op n} {u v : Test (Slot n)} {l : List (Test (Slot n))}

theorem partner_metric (u v : Test (Slot n)) :
    rowMetric (partner u) (partner v) = conj (rowMetric u v) := by
  have t : conjugated (partner v) = partner (conjugated v) := by
    change _ = conjugated (conjugated v) ᵥ* Jslot n
    rw [partner_bar,conjugated_twice]
  rw [rowMetric,t,partner_dot]
  rfl

theorem Away.partner_closed (h : Away u (pairedRows l)) : Away (partner u) (pairedRows l) := by
  induction l with
  | nil => simp [Away,pairedRows]
  | cons v l ih =>
    rw [pairedRows] at h ⊢
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · have t := partner_metric u (partner x)
      rw [h _ (by simp),map_zero,partner_twice] at t
      have g : rowMetric (partner u) (-x) = -rowMetric (partner u) x := by
        rw [rowMetric,rowMetric,show conjugated (-x) = -conjugated x by
          funext j; exact map_neg conj (x j),dotProduct_neg]
      rwa [g,neg_eq_zero] at t
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [partner_metric,h _ List.mem_cons_self,map_zero]
    · exact ih (fun y hy => h y (by simp [hy])) x hx

theorem extend_unit (h : RowFrame P (pairedRows l)) (p : Quaternionic P)
    (i : inSpace P u) (t : rowMetric u u = 1) (q : Away u (pairedRows l)) :
    RowFrame P (pairedRows (u::l)) := by
  rw [pairedRows]
  refine .cons i t ?_ (.cons (i.partner_mem p) (partner_unit u t) q.partner_closed h)
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact rowMetric_swap (partner_orthogonal _)
  · exact q v hv

#print axioms XuGap.OriginalMeasure.Occupied.partner_metric
#print axioms XuGap.OriginalMeasure.Occupied.Away.partner_closed
#print axioms XuGap.OriginalMeasure.Occupied.extend_unit

end XuGap.OriginalMeasure.Occupied
