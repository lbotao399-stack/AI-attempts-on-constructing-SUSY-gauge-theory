import YM.CF.Fock.Reap
/-! Actual original relative filled initial state is exactly the native
pair polynomial, using original ripe and seedR, not an arbitrary
scalar multiple. The literal physical site-spin initial polynomial
will be recovered from the actual spin blocks, separately. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 850000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortNativePackedInitialSeed432(s:Finset n)(V:UNI n)
    (hsk:V.valᵀ= -V.val)(hB:Commute (cutM s) V.val):
    acts (exp (seedR s V.val)) (filled (cutM s) V.val)=pairWave V.val:=by
  have h:=ripe s V hsk hB
  unfold filled
  rw [cutLine,cut_oneAct]
  exact h.symm
end
end Paper
#print axioms Paper.actualPortNativePackedInitialSeed432
