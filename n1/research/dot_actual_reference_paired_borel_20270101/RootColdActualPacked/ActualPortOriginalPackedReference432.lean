import YM.CF.Lattice.Reference
import ActualPortNativePackedInitialSeed432
/-! Actual original Model reference is exactly the relative filled
cut state, with the original unit Pf phase. No freely chosen phase.
The native original scalar product with this reference is literally
the corresponding occupied matrix entry. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Fock YM.Lattice Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 950000
variable {N:Side}
theorem actualPortOriginalPackedReference432(x:Site N→Vect)(hx:∀i,‖x i‖=1):
    filled (cutM (upperP N)) (Cfield x)=linearB N:=by
  unfold filled
  rw [cutLine,cut_oneAct,linearB,←pf_free x hx]
  rfl
theorem actualPortOriginalPackedReferenceNorm432(N:Side):‖linearB N‖=1:=by
  rw [linearB,norm_smul,unit_phase]
  simp [basisKet]
theorem actualPortOriginalPackedInitial432(x:Site N→Vect)(hx:∀i,‖x i‖=1):
    acts (exp (seedR (upperP N) (Cfield x))) (linearB N)=pairWave (Cfield x):=
  (harvest x hx).symm
theorem actualPortOriginalPackedReferenceEntry432(A:FC (Model N)):
    ⟪linearB N,acts A (linearB N)⟫_ℂ=A (upperP N) (upperP N):=
  bra_fix A
end
end Paper
#print axioms Paper.actualPortOriginalPackedReference432
#print axioms Paper.actualPortOriginalPackedReferenceNorm432
#print axioms Paper.actualPortOriginalPackedInitial432
#print axioms Paper.actualPortOriginalPackedReferenceEntry432
