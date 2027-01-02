import ActualPortOriginalReflectedPackedAdditiveRatio432
import ActualPortTargetNativeSeedAdditiveRatio432
/-! Actual original literal signed reflected/direct word, now on the
full native seedR/dg/mass packed carrier (not just CFC ket). Same
original parity/AP seam/scale, actual p143 separation and additive
matrix target law. Target IsMirror orientation remains distinct. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 1100000
variable {B m:Side}[LinearOrder (Tx (CSide m B) (Fin 3))]
  [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
  [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
def actualPortOriginalReflectedNativeSeedAdditiveRatio432(X:Sheen m B)(o:Site (CSide m B))(R β rCut:ℝ)
    (i:Axis)(d:Site (CSide m B))(u mu:ℝ)(hmu: -1<mu)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432))
    (hw:(w.map Prod.fst).Nodup)(hv:(v.map Prod.fst).Nodup)
    (hp:∀ x∈w++v,0<((node x.1) i).val∧((node x.1) i).val<(CSide m B).val) :=
  congrArg (fun z:ℂ=>actualPortPhysicalReflectedPairScalar432 (B:=B) (m:=m) o R d w v*z)
    (actualPortTargetNativeSeedAdditiveRatio432 β rCut d u mu hmu
      (fun U=>actualPortPhysicalReflectedConstRoster432 X U i d Z w v)
      (fun U=>actualPortPhysicalReflectedConstRosterSeparated432 X U i d Z w v hw hv hp))
end
end Paper
#print axioms Paper.actualPortOriginalReflectedNativeSeedAdditiveRatio432
