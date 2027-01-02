import ActualPortTargetNegativePackedAdditiveRatio432
import ActualPortPhysicalReflectedPairSeparated432
/-! Exact original signed reflected/direct local source roster in the
finite actual packed additive law. Same original scalar parity/AP
seam/scale retained, actual positive-node separation proves Nodup.
No identification with target IsMirror orientation or fitted law. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 1100000
variable {B m:Side}[LinearOrder (Tx (CSide m B) (Fin 3))]
  [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
  [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
def actualPortPhysicalReflectedConstRoster432(X:Sheen m B)(U:Skin m B)(i:Axis)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):=
  (actualPortPhysicalReflectedPairRoster432 X U i d Z w v).map
    (fun e=>((e.1,(0,e.2)):Site (CSide m B)×ActualPortLocalConstCoeff432))
theorem actualPortPhysicalReflectedConstRosterSeparated432(X:Sheen m B)(U:Skin m B)(i:Axis)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432))
    (hw:(w.map Prod.fst).Nodup)(hv:(v.map Prod.fst).Nodup)
    (hp:∀ x∈w++v,0<((node x.1) i).val∧((node x.1) i).val<(CSide m B).val):
    ((actualPortPhysicalReflectedConstRoster432 X U i d Z w v).map Prod.fst).Nodup:=by
  simpa [actualPortPhysicalReflectedConstRoster432,List.map_map,Function.comp_def] using
    actualPortPhysicalReflectedPairSeparated432 X U i d Z w v hw hv hp

def actualPortOriginalReflectedPackedAdditiveRatio432(X:Sheen m B)(o:Site (CSide m B))(R β rCut:ℝ)
    (i:Axis)(d:Site (CSide m B))(u mu:ℝ)(hmu: -1<mu)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432))
    (hw:(w.map Prod.fst).Nodup)(hv:(v.map Prod.fst).Nodup)
    (hp:∀ x∈w++v,0<((node x.1) i).val∧((node x.1) i).val<(CSide m B).val) :=
  congrArg (fun z:ℂ=>actualPortPhysicalReflectedPairScalar432 (B:=B) (m:=m) o R d w v*z)
    (actualPortTargetNegativePackedAdditiveRatio432 β rCut d u mu hmu
      (fun U=>actualPortPhysicalReflectedConstRoster432 X U i d Z w v)
      (fun U=>actualPortPhysicalReflectedConstRosterSeparated432 X U i d Z w v hw hv hp))
end
end Paper
#print axioms Paper.actualPortPhysicalReflectedConstRosterSeparated432
#print axioms Paper.actualPortOriginalReflectedPackedAdditiveRatio432
