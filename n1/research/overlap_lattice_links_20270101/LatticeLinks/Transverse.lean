import LatticeLinks.Sorting
import LatticeLinks.Commutators

/-! An actual transverse shift is close to the copied shift after reordering. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
open AffineLinks IndexFour
open scoped Kronecker
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1AdjointAlgebraU01
open SplitIndex
namespace LatticeLinks

variable {X : Type} [Fintype X] [DecidableEq X]
variable (S : Sites X) (μ : Fin 4) (U : Links X)

omit [Fintype X] [DecidableEq X] in
theorem transverse_link (d : Defect S U (1/96)) {i : Fin 4} (hi : i ≠ μ)
    (x : X × Fin 3) :
    gap (links S μ U (x,i)) (copied U (x,i)) ≤ 1/12 := by
  obtain ⟨x,k⟩ := x
  have a := (ends S μ U (b:=1) (by norm_num) d x i hi k).1
  exact a.trans (by linarith [(height k).2])

theorem actual_norm (d : Defect S U (1/96)) {i : Fin 4} (hi : i ≠ μ) :
    ‖hop (S.split μ) (adj (links S μ U)) i - hop (S.split μ) (adj (copied U)) i‖ ≤ 1/6 :=
  hop_norm _ _ _ _ (transverse_link S μ U d hi)

theorem transverse_shift [Nonempty X] (d : Defect S U (1/96)) {i : Fin 4} (hi : i ≠ μ) :
    ‖hop (S.split μ) (adj (links S μ U)) i * move (order X) -
      move (order X) * diag (fun _ => hop S (adj U) i)‖ ≤ 1/6 := by
  have iso : WilsonCompare.Iso (move (order X)) := ⟨move_src _,move_dst _⟩
  rw [← colour_copy S μ U hi,← Matrix.sub_mul]
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [iso.norm,mul_one]
  exact actual_norm S μ U d hi

end LatticeLinks

#print axioms LatticeLinks.transverse_link
#print axioms LatticeLinks.actual_norm
#print axioms LatticeLinks.transverse_shift
