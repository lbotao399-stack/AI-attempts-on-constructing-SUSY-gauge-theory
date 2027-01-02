import ActualPortPackedNegativeSigma432
import ActualPortHeatPackedAnalyticMassReader432
import ActualPortPackedQuantCommonPhase432
import ActualPortPackedReferenceCommonPhase432
/-! One inverse native common phase defines the negative-J packed
read of an arbitrary PRE polynomial. The exact negative X generator
word is then recovered, not independently selected. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset NormedSpace
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 750000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
def actualPortPackedNegativeMark432(s:Finset n)(J:Op n)
    (hSupport:∀i j,j∉s→(J*cutM s) i j=0)(O:actualPortGrass432 n):FC n:=
  twist (star (quantU (actualPortPackedPhase432 (n:=n))))
    (cc (actualPortNativeReaderAlg432 s (J*cutM s) hSupport O))
theorem actualPortPackedNegativeMarkPhase432(s:Finset n)(J:Op n)
    (hSupport:∀i j,j∉s→(J*cutM s) i j=0)(O:actualPortGrass432 n):
    twist (quantU (actualPortPackedPhase432 (n:=n))) (actualPortPackedNegativeMark432 s J hSupport O)=
      cc (actualPortNativeReaderAlg432 s (J*cutM s) hSupport O):=by
  unfold actualPortPackedNegativeMark432
  simpa only [star_star] using twist_inv (star (quantU (actualPortPackedPhase432 (n:=n))))
    (cc (actualPortNativeReaderAlg432 s (J*cutM s) hSupport O))
theorem actualPortPackedNegativeMarkWord432(s:Finset n)(J:Op n)
    (hSupport:∀i j,j∉s→(J*cutM s) i j=0)(hJ:cc J=J)(hJ2:J*J= -1)
    (hCross:∀i j,¬(i∈s↔j∈s)→J i j=0)(l:List n):
    actualPortPackedNegativeMark432 s J hSupport (actualPortGrassWord432 l)=
      (l.map (actualPortPackedNegativeSigma432 s J)).prod:=by
  apply (twist (quantU (actualPortPackedPhase432 (n:=n)))).injective
  change twist (quantU (actualPortPackedPhase432 (n:=n))) (actualPortPackedNegativeMark432 s J hSupport (actualPortGrassWord432 l))=
    twist (quantU (actualPortPackedPhase432 (n:=n))) ((l.map (actualPortPackedNegativeSigma432 s J)).prod)
  rw [actualPortPackedNegativeMarkPhase432,actualPortPackedNegativeSigmaWord432 s J hJ2 hCross]
  have hreal:cc (J*cutM s)=J*cutM s:=by rw [cc_mul,hJ,cut_real]
  induction l with
  | nil=>simp [actualPortGrassWord432]
  | cons i l ih=>
    simp only [actualPortGrassWord432,List.map_cons,List.prod_cons] at ih ⊢
    rw [map_mul,cc_mul,actualPortNativeReaderAlgAntiGen432 s (J*cutM s) hSupport hreal i,ih]
end
end Paper
#print axioms Paper.actualPortPackedNegativeMarkPhase432
#print axioms Paper.actualPortPackedNegativeMarkWord432
