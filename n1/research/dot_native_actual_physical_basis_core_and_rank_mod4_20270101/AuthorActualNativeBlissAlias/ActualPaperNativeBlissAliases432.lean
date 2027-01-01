import YM.CF.Pastry.Bliss
import ActualPaperNativeScalarCook432
set_option autoImplicit false
namespace Paper
open YM YM.CF YM.CF.Pastry YM.CF.Fock
noncomputable section
variable {I J:Type*}[Fintype I][LinearOrder I][Fintype J][LinearOrder J]
theorem actualPaperNativeBlissPaneAlias432(z:ℂ):
    pane (hollow z:Dough I)=z:=hullB z
theorem actualPaperNativeBlissCookAlias432(v:Poly I J)(z:ℂ):
    v.cook (hollow z)=z • 1:=cookH z v
end
end Paper
#print axioms YM.CF.Pastry.hullB
#print axioms YM.CF.Pastry.cookH
#print axioms YM.CF.Pastry.expReal
#print axioms Paper.actualPaperNativeBlissPaneAlias432
#print axioms Paper.actualPaperNativeBlissCookAlias432
