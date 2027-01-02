import ActualPortPackedColorPair432
import ActualPortTargetHeatOrderedCut432
import ActualPortSeamGaussian432
import ActualPortTargetProperShapeHeat432
/-! The literal same physical color basis plus AP seam is one common
unitary on the actual paired-charge and heat read, with its true
cut-block support. No physical source coefficient fit. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1200000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
local notation "n" => Tx N (Fin 3)
def actualPortPackedTargetBasis432(d:Site N):UNI n:=
  actualPortSeamUnitary432 N (Fin 3) d * actualPortColorChange432 N actualPortMajoranaColorUnit432
theorem actualPortPackedTargetBasisCross432(d:Site N)(i j:n)
    (h:¬(i∈actualPortTargetLowerCut432 N↔j∈actualPortTargetLowerCut432 N)):
    (actualPortPackedTargetBasis432 d).val i j=0:=by
  rcases i with ⟨x,b,a⟩
  rcases j with ⟨y,c,z⟩
  have he:b≠c:=by
    intro he;subst c
    exact h (by simp [actualPortTargetLowerCut432,actualPortTargetLowerCutCore432])
  unfold actualPortPackedTargetBasis432
  change ((actualPortSeamUnitary432 N (Fin 3) d).val*
    (actualPortColorChange432 N actualPortMajoranaColorUnit432).val) (x,b,a) (y,c,z)=_
  rw [show (actualPortSeamUnitary432 N (Fin 3) d).val=
    jump (Equiv.refl (Site N)) (fun x=>actualPortSeamSiteSign432 d x • (1:Op (SpinIdx×Fin 3))) from rfl]
  unfold actualPortColorChange432
  simp only [jump_mul,Equiv.refl_trans,Equiv.refl_apply]
  simp [jump_apply,Algebra.smul_mul_assoc,Matrix.kronecker_apply,Matrix.one_apply,he]
theorem actualPortPackedTargetBasisPair432(d:Site N)(v:Site N→Vect):
    congrC (actualPortPackedTargetBasis432 d)
      (actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (Cfield v))=
        spin N (Fin 3) spinJ:=by
  let S:=actualPortColorChange432 N actualPortMajoranaColorUnit432
  let E:=actualPortSeamUnitary432 N (Fin 3) d
  let J:=spin N (Fin 3) spinJ
  let Jold:=actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (Cfield v)
  have hJ:cc J=J:=(actualPortTargetSpinJRealityOnly432 N).1
  have hOld:cc Jold=Jold:=by
    unfold Jold
    rw [actualPortNativeCfieldReindex432,jump_cc]
    congr 1
    funext x
    have hs:cc spinJ=spinJ:=by ext i j;fin_cases i <;> fin_cases j <;> simp [spinJ]
    have hp:cc Pair.pairing=Pair.pairing:=by rw [cc,Pair.pairing_star,Pair.pairing_trans]
    rw [op_cc_kron,hs,hp]
  have hs:S.val*Jold*S.valᵀ=J:=actualPortRealPairCongruenceInverse432 S J Jold hJ hOld
    (actualPortPackedColorPairNative432 N v)
  unfold congrC actualPortPackedTargetBasis432
  change (E.val*S.val)*Jold*(E.val*S.val)ᵀ=J
  rw [transpose_mul]
  calc
    _=E.val*(S.val*Jold*S.valᵀ)*E.valᵀ:=by noncomm_ring
    _=E.val*J*E.valᵀ:=by rw [hs]
    _=J:=by
      rw [actualPortSeamUnitaryTranspose432]
      nth_rw 2 [←actualPortSeamUnitaryStar432]
      rw [←twist_formula]
      exact actualPortSeamSpin432 d spinJ
theorem actualPortPackedTargetBasisH432(d:Site N)(U:Bkg (More N)):
    twist (actualPortPackedTargetBasis432 d)
      (actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (frame matter (links U) (anticut N)).H)=
        actualPortTargetFineH432 d (actualPortNativeGaugeField432 U):=by
  unfold actualPortPackedTargetBasis432
  rw [Fock.twin,actualPortMajoranaFieldTwist432,actualPortMatterHermitianReindex432,
    actualPortColorChangeHermitian432 actualPortColorPauliUnitary432 actualPortSymmetricSquareHom432
      actualPortRealColorHom432 (fun _=>rfl),actualPortSeamHermitian432]
  unfold actualPortTargetFineH432
  rw [actualPortTargetMatrixFineFrame432]
end
end Paper
#print axioms Paper.actualPortPackedTargetBasisCross432
#print axioms Paper.actualPortPackedTargetBasisPair432
#print axioms Paper.actualPortPackedTargetBasisH432
