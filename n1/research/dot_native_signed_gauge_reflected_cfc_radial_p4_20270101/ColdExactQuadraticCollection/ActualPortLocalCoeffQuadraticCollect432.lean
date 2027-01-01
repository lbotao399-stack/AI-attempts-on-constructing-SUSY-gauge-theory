import ActualPortAuxGeneralLocalContactCore432
import ActualPortQuadraticFiniteCollectGeneric432
/-! Actual reflected physical local polynomial expressed in the
generalized local linear/quadratic coefficient roster. The physical
partner site and signed plaquette coefficients are literal; no
unregistered ambient coefficient or local contact is supplied. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1600000
/-- Ordered product of any two linear local Grassmann forms, with the
outer spin/color coefficient retained. -/
theorem actualPortLocalCoeffQuadraticCollect432 {N:Side}[LinearOrder (AuxTx432 N)]
    {ι:Type*}[Fintype ι](y:Site N)(W:ι→ℂ)(K L:ι→ActualPortLocalIndex432→ℂ):
    (∑h,W h • ((∑p,K h p•actualPortGrassGen432 (y,p.1,p.2)) *
                   (∑q,L h q•actualPortGrassGen432 (y,q.1,q.2))))=
      ∑p,∑q,(∑h,W h*K h p*L h q) •
        (actualPortGrassGen432 (y,p.1,p.2)*actualPortGrassGen432 (y,q.1,q.2)):=by
  exact actualPortQuadraticFiniteCollectGeneric432 W K L
    (fun p=>actualPortGrassGen432 (y,p.1,p.2)) (fun q=>actualPortGrassGen432 (y,q.1,q.2))
end
end Paper
#print axioms Paper.actualPortLocalCoeffQuadraticCollect432
