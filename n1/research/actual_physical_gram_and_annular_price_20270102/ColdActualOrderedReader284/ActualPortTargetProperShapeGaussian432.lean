import ActualPortTargetProperShapeCharge432
/-! Actual determinant-one exterior change for same native proper
shape unitary in physical target color/cut. One exact marked
polynomial transform, common to both ordinary CFC and heat kernels.
No arbitrary separate normalization or target label/fit registration. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.CF.SU YM.Lattice Matrix
open scoped Matrix BigOperators Matrix.Norms.L2Operator Kronecker
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]

theorem actualPortTargetChargeReal432(N:Side):
    cc (spin N (Fin 3) actualPortTargetChargeLight432)=spin N (Fin 3) actualPortTargetChargeLight432:=by
  ext ⟨x,b,c⟩ ⟨y,d,e⟩
  by_cases h:x=y
  · subst y
    fin_cases b <;> fin_cases d <;> by_cases hce:c=e <;> simp [spin,jump_apply,actualPortTargetChargeLight432,cc,Matrix.one_apply,hce]
  · simp [spin,jump_apply,cc,h]

theorem actualPortTargetShapeChargeTranspose432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)(d:Site N):
    (actualPortNativeShapeRealCut432 N a S d).valᵀ*spin N (Fin 3) actualPortTargetChargeLight432*
      (actualPortNativeShapeRealCut432 N a S d).val=spin N (Fin 3) actualPortTargetChargeLight432:=by
  let W:=(actualPortNativeShapeRealCut432 N a S d)
  let C:=spin N (Fin 3) actualPortTargetChargeLight432
  have hc:W.val*C*W.valᵀ=C:=actualPortTargetShapeCharge432 a S h d
  have hh:=congrArg cc hc
  rw [cc_mul,cc_mul,actualPortTargetChargeReal432,
    show cc W.valᵀ=star W.val from by ext i j; simp [cc,Matrix.star_apply]] at hh
  have hu:W.valᵀ*cc W.val=1:=by
    have hs:star (cc W.val)=W.valᵀ:=by ext i j;simp [cc,Matrix.star_apply]
    have hu0:star (ccU W).val*(ccU W).val=1:=(ccU W).property.1
    rw [show (ccU W).val=cc W.val from rfl,hs] at hu0
    exact hu0
  change W.valᵀ*C*W.val=C
  calc
    _=W.valᵀ*(cc W.val*C*star W.val)*W.val:=by rw [hh]
    _=(W.valᵀ*cc W.val)*C*(star W.val*W.val):=by noncomm_ring
    _=C:=by rw [hu,W.property.1,one_mul,mul_one]

theorem actualPortTargetShapeGaussianMarked432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)(d:Site N)
    (K:Op (Tx N (Fin 3)))(O:actualPortGrass432 (Tx N (Fin 3))):
    let W:=actualPortNativeShapeRealCut432 N a S d
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    actualPortBerezinLight432 (actualPortGrassGaussian432 (C*twist W K)*O)=
      actualPortBerezinLight432 (actualPortGrassGaussian432 (C*K)*
        ExteriorAlgebra.map W.valᵀ.toLin' O):=by
  intro W C
  have hC:W.valᵀ*C*W.val=C:=actualPortTargetShapeChargeTranspose432 a S h d
  have hK:W.valᵀ*(C*twist W K)*W.val=C*K:=by
    rw [twist_formula]
    calc
      _=(W.valᵀ*C*W.val)*K*(star W.val*W.val):=by noncomm_ring
      _=C*K:=by rw [hC,W.property.1,mul_one]
  have hb:=actualPortBerezinMapApply432 W.valᵀ.toLin'
    (actualPortGrassGaussian432 (C*twist W K)*O)
  rw [LinearMap.det_toLin',Matrix.det_transpose,actualPortTargetShapeDetOne432 a S h d,one_mul] at hb
  have hg:ExteriorAlgebra.map W.valᵀ.toLin' (actualPortGrassGaussian432 (C*twist W K))=
      actualPortGrassGaussian432 (W.valᵀ*(C*twist W K)*(W.valᵀ)ᵀ):=by
    exact actualPortGrassMapGaussian432 W.valᵀ (C*twist W K)
  rw [map_mul,hg,Matrix.transpose_transpose,hK] at hb
  exact hb.symm
end
end Paper
#print axioms Paper.actualPortTargetChargeReal432
#print axioms Paper.actualPortTargetShapeChargeTranspose432
#print axioms Paper.actualPortTargetShapeGaussianMarked432
