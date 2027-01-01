import ActualPortNativeChiralCharge432
import ActualPortRawFirstQuadraticReindex432
import ActualPortMarkedFinalCore432

/-! The original SU(2) postC charge is literally independent of the
Sheen data: the original fullM in the actual three-color matter
representation is constant. Hence the original reference branch
of the marked finite fiber has no configuration-dependent scalar. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
noncomputable section
set_option maxHeartbeats 800000
variable {m B:Side}

theorem actualPortNativeCfieldIndependent432 (N:Side)(v w:Site N→Vect):
    Cfield v=Cfield w:=by
  apply (actualIndexReindex432 (actualPortMatterFieldEquiv432 N)).injective
  rw [actualPortNativeCfieldReindex432 N v,actualPortNativeCfieldReindex432 N w]

theorem actualPortOriginalPostCIndependent432 (X Y:Sheen m B):
    postC X=postC Y:=by
  let N:=CSide m B
  change actualIndexReindex432 (helix N) (Cfield (hook X ∘ node))=
    actualIndexReindex432 (helix N) (Cfield (hook Y ∘ node))
  rw [actualPortNativeCfieldIndependent432 N (hook X ∘ node) (hook Y ∘ node)]

theorem actualPortOriginalMarkedReferenceIndependent432
    (X Y:Sheen m B)[LinearOrder (Single (CSide m B)⊕Single (CSide m B))]:
    actualPortMarkedNativeFiber432 (Tset (CSide m B))ᶜ (postC X) (tickA (CSide m B)) []=
      actualPortMarkedNativeFiber432 (Tset (CSide m B))ᶜ (postC Y) (tickA (CSide m B)) []:=by
  rw [actualPortOriginalPostCIndependent432 X Y]

end
end Paper
#print axioms Paper.actualPortNativeCfieldIndependent432
#print axioms Paper.actualPortOriginalPostCIndependent432
#print axioms Paper.actualPortOriginalMarkedReferenceIndependent432
