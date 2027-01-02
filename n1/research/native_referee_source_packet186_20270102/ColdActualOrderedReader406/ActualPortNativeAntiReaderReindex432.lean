import ActualPortPackedReindex432
import ActualPortNativeAntiGenerator432
import ActualPortGrassExteriorReindex432
/-! Actual bijective Fock relabeling of arbitrary anti-reader polynomial
on the exact image cut. Native lower charge coefficients reindex with
the same physical letters; no phase or support selector. -/
namespace Paper
open YM YM.CF YM.CF.Fock YM.CF.Spark Matrix Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {n m:Type*}[Fintype n][LinearOrder n][Fintype m][LinearOrder m]
  [LinearOrder (n⊕n)][LinearOrder (m⊕m)]
theorem actualPortCrossFourier432(E:n≃m)(s:Finset n)(J:Op n)(i:n):
    crossL E (actualPortNativeFourierOp432 (s.map E.toEmbedding) (portW E J) (E i))=
      actualPortNativeFourierOp432 s J i:=by
  have hm:E i∈s.map E.toEmbedding↔i∈s:=by simp
  unfold actualPortNativeFourierOp432
  by_cases hi:i∈s
  · rw [if_pos hi,if_pos (hm.mpr hi)]
    change actualPortCrossLinear432 E _=_
    rw [map_neg,map_sum]
    congr 1
    symm
    apply Fintype.sum_equiv E _ _
    intro r
    rw [map_smul]
    change J i r • takeF r=portW E J (E i) (E r) • crossL E (takeF (E r))
    rw [(cx_p E r).2]
    simp [portW]
  · rw [if_neg hi,if_neg (by simpa [hm] using hi),(cx_p E i).1]
theorem actualPortCrossAntiReader432(E:n≃m)(s:Finset n)(J:Op n)
    (hS:∀i r,r∉s→J i r=0)(hT:∀i r,r∉s.map E.toEmbedding→portW E J i r=0)
    (hJ:cc J=J)(hTreal:cc (portW E J)=portW E J)(O:actualPortGrass432 n):
    crossL E (cc (actualPortNativeReaderAlg432 (s.map E.toEmbedding) (portW E J) hT
      (actualPortExteriorReindex432 E O)))=
      cc (actualPortNativeReaderAlg432 s J hS O):=by
  let R:=actualPortNativeReaderAlg432 s J hS
  let T:=actualPortNativeReaderAlg432 (s.map E.toEmbedding) (portW E J) hT
  let X:=actualPortCrossAlg432 E
  let S:=actualPortExteriorReindex432 E
  change X (cc (T (S O)))=cc (R O)
  have hg(i:n):X (cc (T (S (actualPortGrassGen432 i))))=cc (R (actualPortGrassGen432 i)):=by
    dsimp only [R,T,S]
    rw [actualPortExteriorReindexGen432,actualPortNativeReaderAlgAntiGen432 _ _ _ hTreal,
      actualPortNativeReaderAlgAntiGen432 _ _ _ hJ]
    exact actualPortCrossFourier432 E s J i
  induction O using ExteriorAlgebra.induction with
  | algebraMap z=>simp [Algebra.algebraMap_eq_smul_one,cc_smul,cc_one]
  | ι v=>
    have hv:v=∑i:n,v i • Pi.single i (1:ℂ):=by ext i;simp [Pi.single_apply]
    rw [hv,map_sum,map_sum,map_sum,actualPortCCSum432,map_sum,map_sum,actualPortCCSum432]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [map_smul,cc_smul]
    congr 1
    exact hg i
  | mul x y hx hy=>rw [map_mul,map_mul,cc_mul,map_mul,hx,hy,map_mul,cc_mul]
  | add x y hx hy=>rw [map_add,map_add,cc_add,map_add,hx,hy,map_add,cc_add]
end
end Paper
#print axioms Paper.actualPortCrossFourier432
#print axioms Paper.actualPortCrossAntiReader432
