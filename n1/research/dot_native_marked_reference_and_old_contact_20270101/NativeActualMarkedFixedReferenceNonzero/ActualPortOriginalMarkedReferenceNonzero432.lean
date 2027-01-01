import ActualPortAuxBlockSecondIntegral432
import ActualPortNativeChargeSkew432
import ActualPortOriginalMarkedNativeFiber432

/-! The native fixed reference of the original marked branch is
nonzero by the exact full block shear and the true two-copy Berezin
factorization. It is a fixed reference projector, not an assumption
about the interacting overlap at all gauge configurations. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]

theorem actualPortNativeCutSignUnitary432(s:Finset n):
    cutM s-(1-cutM s)∈unitary (Op n):=by
  let B:=cutM s
  let G:=B-(1-B)
  have hB:B*B=B:=(cutM_idp s).1
  have hBs:star B=B:=(cutM_idp s).isSelfAdjoint.star_eq
  have hGs:star G=G:=by unfold G;rw [star_sub,star_sub,star_one,hBs]
  have hGG:G*G=1:=by
    unfold G
    calc
      _=4 • (B*B)-4 • B+1:=by noncomm_ring
      _=_:=by rw [hB,sub_self,zero_add]
  exact ⟨by rw [hGs,hGG],by rw [hGs,hGG]⟩

theorem actualPortNativeMarkedReferenceNonzero432(s:Finset n)(C:Op n)
    (hC:Cᵀ= -C)(hCr:cc C=C)(hU:C∈unitary (Op n))(hB:Commute (cutM sᶜ) C):
    actualPortMarkedNativeFiber432 s C (cutM sᶜ) []≠0:=by
  let B:=cutM sᶜ
  let G:=B-(1-B)
  let A:=C*G
  have hBu:B*B=B:=(cutM_idp sᶜ).1
  have hD:B*B+(1-B)*(1-B)=1:=by
    calc _=2 • (B*B)-2 • B+1:=by noncomm_ring
         _=_:=by rw [hBu,sub_self,zero_add]
  have hAu:A∈unitary (Op n):=mul_mem hU (actualPortNativeCutSignUnitary432 sᶜ)
  have hAs:Aᵀ= -A:=
    (actualPortNativeChargeSkew432 B C (cutM_idp sᶜ) sᶜ hC hCr
      (by rw [cut_real];exact hB.eq) hB).2
  have hAn:(-A)∈unitary (Op n):=by
    constructor
    · rw [star_neg,neg_mul_neg];exact hAu.1
    · rw [star_neg,neg_mul_neg];exact hAu.2
  have hAns:(-A)ᵀ= -(-A):=by rw [transpose_neg,hAs]
  have h1:=actualPortReferenceUnitaryNonzero432 A hAu hAs
  have h2:=actualPortReferenceUnitaryNonzero432 (-A) hAn hAns
  unfold actualPortMarkedNativeFiber432
  dsimp only
  change actualPortBerezinLight432
    (actualPortGrassGaussian432 (actualPortMarkedNativeKernel432 C G (B*B+(1-B)*(1-B)))*
      actualPortGrassWord432 ([]:List (n⊕n)))≠0
  rw [hD]
  have hk:actualPortMarkedNativeKernel432 C G 1=actualPortAuxPreKernel432 A A:=by
    unfold actualPortMarkedNativeKernel432 actualPortAuxPreKernel432 A
    rw [sub_self,mul_zero,sub_self]
  rw [hk,show actualPortGrassWord432 ([]:List (n⊕n))=1 by rfl,
    actualPortAuxFullShearIntegral432,map_one]
  unfold actualPortAuxEvalNativeCore432
  have hs:=actualPortAuxBlockSecondIntegral432 (-A) A (1:actualPortGrass432 n)
  rw [map_one,mul_one,mul_one] at hs
  rw [mul_one,hs]
  exact mul_ne_zero (mul_ne_zero actualPortAuxBzBlockTopNonzero432 h2) h1

end
end Paper
#print axioms Paper.actualPortNativeCutSignUnitary432
#print axioms Paper.actualPortNativeMarkedReferenceNonzero432
