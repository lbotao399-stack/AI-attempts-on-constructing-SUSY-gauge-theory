import ActualFirstStationaryUncutWilsonJet432
import OriginalActualSixPhysicalRows851

/-! Exact finite normal-equation algebra on the ACTUAL first full
uncut physical Wilson/noise row matrix. The explicit tree injectivity
hypothesis is the physical closed-cochain/flat predictor theorem,
not assumed true for arbitrary cut precision. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix
open scoped Matrix BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)
  (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
  (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree (N*2))
local notation "L0" => actualFirstUncutLtree432 step data cutF T
local notation "H0" => actualFirstUncutHtree432 step data cutF T

/-- Exact algebraic reduction of the full physical Hessian gap's
finite nonsingularity to its literal linear Wilson/noise rows. -/
theorem actualFirstUncutHtree_unit432
    (hL:Function.Injective (fun v:actualOrdinaryStationaryActive T→ℝ=>L0 *ᵥ v)):
    IsUnit H0.det:=by
  apply (Matrix.isUnit_iff_isUnit_det H0).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  have hz:H0 *ᵥ (x-y)=0:=by rw [Matrix.mulVec_sub,he,sub_self]
  have hzL:L0 *ᵥ (x-y)=0:=by
    apply dotProduct_self_eq_zero.mp
    rw [XuGap.ActualSixPhysicalRows851.dot_adjoint,Matrix.mulVec_mulVec]
    change (x-y) ⬝ᵥ (H0 *ᵥ (x-y))=0
    rw [hz,dotProduct_zero]
  apply sub_eq_zero.mp
  apply hL
  rw [hzL,Matrix.mulVec_zero]

/-- Actual linear response solves the exact finite **full** normal
equation. A chosen window Csym cannot be substituted for H0^-1. -/
theorem actualFirstUncutLinTree_normal432
    (hdet:IsUnit H0.det)(B:FirstStationaryPotential M):
    H0 *ᵥ actualFirstUncutLinTreeVec432 step data cutF T B=
      - (L0ᵀ *ᵥ actualFirstUncutE1_432 step data cutF 0 B):=by
  unfold actualFirstUncutLinTreeVec432
  rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hdet,Matrix.one_mulVec]

/-- Exact quadratic correction solves the full measured force
normal equation on this same physical H0; not a fresh fitted inverse. -/
theorem actualFirstUncutQuadraticTree_normal432
    (hdet:IsUnit H0.det)(B:FirstStationaryPotential M):
    let F:=actualFirstUncutForce2_432 step data cutF T
      (actualFirstUncutAlinear432 step data cutF T B) B
    H0 *ᵥ (- (H0⁻¹ *ᵥ F)) = -F:=by
  dsimp
  rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hdet,Matrix.one_mulVec]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstUncutHtree_unit432
#print axioms Step17Source.Occupied.Marked.actualFirstUncutLinTree_normal432
#print axioms Step17Source.Occupied.Marked.actualFirstUncutQuadraticTree_normal432
