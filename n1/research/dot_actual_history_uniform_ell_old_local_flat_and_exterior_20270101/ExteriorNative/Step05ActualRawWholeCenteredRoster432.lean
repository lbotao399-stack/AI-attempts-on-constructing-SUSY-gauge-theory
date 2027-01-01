import Step05ActualRawCenterContractRoster432
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-! Complete original whole raw centering order includes reverse
after changeForm; exact reversed finite term roster retains parity
and original scalar coefficient. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open CliffordAlgebra
variable {V:Type*}[AddCommGroup V][Module ℂ V]
local notation "Ext" => ExteriorAlgebra ℂ V

def actualRawCenterTermReverse432 (t:ActualRawCenterWordTerm432 V):
    ActualRawCenterWordTerm432 V:=(t.1,t.2.reverse)

theorem actualRawCenterWordReverse432 (l:List V):
    reverse (Q:=(0:QuadraticForm ℂ V)) (actualExteriorVectorWord432 l)=
      actualExteriorVectorWord432 l.reverse:=by
  unfold actualExteriorVectorWord432
  rw [reverse_prod_map_ι,List.map_reverse]

theorem actualRawCenterTermReverseValue432 (t:ActualRawCenterWordTerm432 V):
    actualRawCenterTermValue432 (actualRawCenterTermReverse432 t)=
      reverse (Q:=(0:QuadraticForm ℂ V)) (actualRawCenterTermValue432 t):=by
  unfold actualRawCenterTermReverse432 actualRawCenterTermValue432
  rw [map_smul,actualRawCenterWordReverse432]

theorem actualRawCenterReverseSum432 (l:List (ActualRawCenterWordTerm432 V)):
    actualRawCenterTermSum432 (l.map actualRawCenterTermReverse432)=
      reverse (Q:=(0:QuadraticForm ℂ V)) (actualRawCenterTermSum432 l):=by
  induction l with
  | nil=>simp [actualRawCenterTermSum432]
  | cons t l ih=>
    change actualRawCenterTermValue432 (actualRawCenterTermReverse432 t)+
      actualRawCenterTermSum432 (l.map actualRawCenterTermReverse432)=
      reverse (Q:=(0:QuadraticForm ℂ V))
        (actualRawCenterTermValue432 t+actualRawCenterTermSum432 l)
    rw [actualRawCenterTermReverseValue432,ih,map_add]

def actualRawWholeCenteredRoster432 (B:LinearMap.BilinForm ℂ V)(l:List V):
    List (ActualRawCenterWordTerm432 V):=
  (actualRawCenterChangeRoster432 B l).map actualRawCenterTermReverse432

theorem actualRawWholeCenteredRosterValue432 (B:LinearMap.BilinForm ℂ V)
    (hB:B.toQuadraticMap=(0:QuadraticForm ℂ V)-0)(l:List V):
    actualRawCenterTermSum432 (actualRawWholeCenteredRoster432 B l)=
      reverse (Q:=(0:QuadraticForm ℂ V)) (changeForm hB (actualExteriorVectorWord432 l)):=by
  unfold actualRawWholeCenteredRoster432
  rw [actualRawCenterReverseSum432,actualRawCenterChangeRosterValue432 B hB l]

theorem actualRawWholeCenteredRosterParity432 (B:LinearMap.BilinForm ℂ V)(l:List V):
    ∀t∈actualRawWholeCenteredRoster432 B l,t.2.length%2=l.length%2:=by
  intro t ht
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp ht
  simpa [actualRawCenterTermReverse432] using actualRawCenterChangeRosterParity432 B l w hw

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualRawWholeCenteredRosterValue432
#print axioms Step17Source.Occupied.HardTwo.actualRawWholeCenteredRosterParity432

