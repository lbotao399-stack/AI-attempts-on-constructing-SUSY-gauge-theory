import LatticeLinks.Longitudinal
import LatticeLinks.Transverse

/-! Every step preserves the adjoint index, even inside a round. -/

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
variable [Nonempty X]

theorem trisection (h : Defect S U (1/96))
    (k : Tight (frame (S.split μ) (adj (links S μ U)))) :
    signIndex (frame (S.split μ) (adj (links S μ U))).H = signIndex (frame S (adj U)).H := by
  exact SplitIndex.trisect (frame S (adj U)) μ _ (move (order X)) (tight S U h) k
    (move_src _) (move_dst _) (fun i => spins (gammaSpin i)) (spins gradingSpin)
    (final_shift S μ U) (fun _ hi => transverse_shift S μ U h hi)

theorem previous (h : Defect S U (1/120)) (m : ℕ) :
    signIndex (frame (S.level (m+1)) (adj (stream S U (m+1)))).H =
    signIndex (frame (S.level m) (adj (stream S U m))).H := by
  have a := tight_all S U h (m+1)
  rw [stream_next, Sites.level] at a ⊢
  exact trisection _ _ _ (uniform_step S U h m) a

theorem preserved (h : Defect S U (1/120)) (m : ℕ) :
    signIndex (frame (S.level m) (adj (stream S U m))).H = signIndex (frame S (adj U)).H := by
  induction m with
  | zero => rw [stream_zero,Sites.level]
  | succ m ih => exact (previous S U h m).trans ih

def tower (h : Defect S U (1/120)) : IndexFour.Tower S U where
  link := stream S U
  refined := refined S U h
  same j := preserved S U h (4*j)

end LatticeLinks

#print axioms LatticeLinks.trisection
#print axioms LatticeLinks.previous
#print axioms LatticeLinks.preserved
