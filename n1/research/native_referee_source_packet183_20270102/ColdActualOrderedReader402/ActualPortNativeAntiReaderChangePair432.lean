import ActualPortNativeFourierChangePair432
import ActualPortNativeAntiGenerator432
import ActualPortGrassmannCongruence432
/-! Exact arbitrary polynomial anti-reader transformation under a
unitary one-particle change carrying the actual paired-charge form.
The exterior source changes by entrywise conjugate of the same U,
not an independently fitted mark or phase. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 1400000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortNativeAntiReaderChangePair432(s:Finset n)(J K:Op n)(A:UNI n)
    (hSupJ:∀i r,r∉s→J i r=0)(hSupK:∀i r,r∉s→K i r=0)(hJr:cc J=J)(hKr:cc K=K)
    (hCross:∀i j,¬(i∈s↔j∈s)→A.val i j=0)(hJ:J*star A.val=A.valᵀ*K)
    (O:actualPortGrass432 n):
    twist (quantU A) (cc (actualPortNativeReaderAlg432 s J hSupJ O))=
      cc (actualPortNativeReaderAlg432 s K hSupK
        (ExteriorAlgebra.map (cc A.val).toLin' O)):=by
  let R:=actualPortNativeReaderAlg432 s J hSupJ
  let T:=actualPortNativeReaderAlg432 s K hSupK
  let S:=ExteriorAlgebra.map (cc A.val).toLin'
  have hg(i:n):twist (quantU A) (cc (R (actualPortGrassGen432 i)))=
      cc (T (S (actualPortGrassGen432 i))):=by
    dsimp only [R,T,S]
    rw [actualPortNativeReaderAlgAntiGen432 s J hSupJ hJr,
      actualPortNativeFourierChangePair432 s J K A hCross hJ,actualPortGrassMapGen432]
    simp only [map_sum,map_smul,actualPortCCSum432,cc_smul,actualPortNativeReaderAlgAntiGen432 s K hSupK hKr,
      cc_apply,star_star]
  change twist (quantU A) (cc (R O))=cc (T (S O))
  induction O using ExteriorAlgebra.induction with
  | algebraMap z=>
    simp [Algebra.algebraMap_eq_smul_one,cc_smul,cc_one,twist_scalar]
  | ι v=>
    have hv:v=∑i:n,v i • Pi.single i (1:ℂ):=by ext i;simp [Pi.single_apply]
    rw [hv,map_sum,map_sum,actualPortCCSum432,map_sum,map_sum,map_sum,actualPortCCSum432]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [map_smul,cc_smul,twist_scalar]
    congr 1
    exact hg i
  | mul x y hx hy=>rw [map_mul,cc_mul,map_mul,hx,hy,map_mul,map_mul,cc_mul]
  | add x y hx hy=>rw [map_add,cc_add,map_add,hx,hy,map_add,map_add,cc_add]
end
end Paper
#print axioms Paper.actualPortNativeAntiReaderChangePair432
