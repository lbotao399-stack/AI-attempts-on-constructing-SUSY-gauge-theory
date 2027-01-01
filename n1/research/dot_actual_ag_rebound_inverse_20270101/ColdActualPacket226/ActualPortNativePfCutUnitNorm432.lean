import YM.CF.Fock.Reap
/-! Exact generic native cut reference norm with actual pf_unit,
no operator-norm scope conversion or arbitrary scalar. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 800000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortNativePfCutUnitNorm432(A:Op n)(s:Finset n)
    (hU:A∈unitary (Op n))(hS:Aᵀ= -A)(hm:Commute (cutM s) A):
    ‖pf A s‖=1:=pf_unit s ⟨A,hU⟩ hS hm
end
end Paper
#print axioms Paper.actualPortNativePfCutUnitNorm432
