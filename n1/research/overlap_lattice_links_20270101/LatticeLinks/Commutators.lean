import LatticeLinks.Refinement
import IndexFour.FrameNorm
import SplitIndex.Trisect

/-! Control the six adjoint commutators even between complete passes. -/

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

theorem tight (d : Defect S U (1/96)) : Tight (frame S (adj U)) := by
  apply FrameNorm.comm_of_blocks S (adj U) (by norm_num : (0:ℝ) ≤ 1/48)
  intro x i j
  have e := WilsonCompare.distance (U (x,i)*U (S.step i x,j))
    (U (x,j)*U (S.step j x,i))
  simp only [adjoint_mul,fund_mul] at e
  apply e.trans
  have b := d x i j
  simp only [fund] at b
  linarith

theorem tight_all (h : Defect S U (1/120)) (n : ℕ) :
    Tight (frame (S.level n) (adj (stream S U n))) :=
  tight _ _ (uniform_step S U h n)

theorem colour_norm (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    ‖FrameNorm.spin A - FrameNorm.spin B‖ ≤ ‖A-B‖ := by
  letI : CStarAlgebra (Matrix (Fin 3) (Fin 3) ℂ) :=
    { norm_mul_self_le := CStarRing.norm_mul_self_le }
  letI : CStarAlgebra (Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ) :=
    { norm_mul_self_le := CStarRing.norm_mul_self_le }
  rw [← map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le FrameNorm.spin (A-B)

theorem hop_norm (V : Links X) (d : ∀ x, gap (U (x,μ)) (V (x,μ)) ≤ 1/12) :
    ‖hop S (adj U) μ - hop S (adj V) μ‖ ≤ 1/6 := by
  rw [hop,hop,blockShift_sub]
  apply blockShift_norm_le _ _ _ (by norm_num)
  intro x
  apply (colour_norm (adj U x μ).1 (adj V x μ).1).trans
  apply (WilsonCompare.distance _ _).trans
  change 2*gap (U (x,μ)) (V (x,μ)) ≤ _
  linarith [d x]

end LatticeLinks

#print axioms LatticeLinks.tight
#print axioms LatticeLinks.tight_all
#print axioms LatticeLinks.colour_norm
#print axioms LatticeLinks.hop_norm
