import ActualPortNativeChiralCharge432
import ActualPortMajoranaFieldBerezin432
import ActualPortPackedPairPhase432
/-! Actual physical color basis and packed pair sign.  The phased
Majorana field matrix is i times the unphased physical Pauli matrix;
the old real pair matrix maps under the phased unitary to +spinJ,
and under the unphased unitary to the literal packed -spinJ. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1400000
variable {n:Type*}[Fintype n][DecidableEq n]
theorem actualPortRealPairCongruenceInverse432(S:UNI n)(A B:Op n)
    (hA:cc A=A)(hB:cc B=B)(h:S.valᵀ*A*S.val=B):
    S.val*B*S.valᵀ=A:=by
  have hh:=congrArg cc h
  have hc:cc S.valᵀ=star S.val:=by ext i j;rfl
  simp only [cc_mul,hc,hA,hB] at hh
  have h0:cc S.val*S.valᵀ=1:=by
    have hu:=congrArg cc S.property.2
    have hcs:cc (star S.val)=S.valᵀ:=by ext i j;simp [cc]
    simpa only [cc_mul,cc_one,hcs] using hu
  calc
    _=S.val*(star S.val*A*cc S.val)*S.valᵀ:=by rw [hh]
    _=(S.val*star S.val)*A*(cc S.val*S.valᵀ):=by noncomm_ring
    _=_:=by rw [S.property.2,h0,one_mul,mul_one]

theorem actualPortPackedColorPairNative432(N:Side)(v:Site N→Vect):
    let S:=actualPortColorChange432 N actualPortMajoranaColorUnit432
    let J:=spin N (Fin 3) spinJ
    let Jold:=actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (Cfield v)
    S.valᵀ*J*S.val=Jold:=by
  dsimp only
  rw [actualPortNativeCfieldReindex432]
  change (actualPortMajoranaFieldRaw432 N)ᵀ*spin N (Fin 3) spinJ*
    actualPortMajoranaFieldRaw432 N=_
  unfold actualPortMajoranaFieldRaw432 spin
  simp only [jump_replicate,←Matrix.kroneckerMap_transpose,transpose_one,op_kron_mul,one_mul,mul_one]
  rw [actualPortAdjointLightMajoranaIntertwinerPair432]

theorem actualPortPackedColorPairSign432(N:Side)(v:Site N→Vect)
    (hJ:cc (spin N (Fin 3) spinJ)=spin N (Fin 3) spinJ)
    (hOld:cc (actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (Cfield v))=
      actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (Cfield v)):
    let T:=actualPortColorChange432 N actualPortColorPauliUnitary432
    let Jold:=actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (Cfield v)
    T.val*Jold*T.valᵀ= -(spin N (Fin 3) spinJ):=by
  dsimp only
  let S:=actualPortColorChange432 N actualPortMajoranaColorUnit432
  let T:=actualPortColorChange432 N actualPortColorPauliUnitary432
  let J:=spin N (Fin 3) spinJ
  let Jold:=actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (Cfield v)
  have h:=actualPortRealPairCongruenceInverse432 S J Jold hJ hOld
    (actualPortPackedColorPairNative432 N v)
  change S.val*Jold*S.valᵀ=J at h
  have hs:S.val=Complex.I • T.val:=actualPortMajoranaFieldPhase432 N
  rw [hs,transpose_smul] at h
  simp only [Algebra.mul_smul_comm,Algebra.smul_mul_assoc,smul_smul,
    Complex.I_mul_I,neg_one_smul] at h
  have hneg:=congrArg Neg.neg h
  simpa only [neg_neg] using hneg
theorem actualPortPackedColorPairActualSign432(N:Side)(v:Site N→Vect):
    let T:=actualPortColorChange432 N actualPortColorPauliUnitary432
    let Jold:=actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (Cfield v)
    T.val*Jold*T.valᵀ= -(spin N (Fin 3) spinJ):=by
  have hspin:cc spinJ=spinJ:=by ext i j;fin_cases i <;> fin_cases j <;> simp [spinJ]
  have hJ:cc (spin N (Fin 3) spinJ)=spin N (Fin 3) spinJ:=by
    unfold spin
    rw [jump_cc]
    congr 1
    funext x
    rw [op_cc_kron,hspin,cc_one]
  have hp:cc YM.CF.SU.Pair.pairing=YM.CF.SU.Pair.pairing:=by
    rw [cc,YM.CF.SU.Pair.pairing_star,YM.CF.SU.Pair.pairing_trans]
  have hOld:cc (actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (Cfield v))=
      actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (Cfield v):=by
    rw [actualPortNativeCfieldReindex432,jump_cc]
    congr 1
    funext x
    rw [op_cc_kron,hspin,hp]
  exact actualPortPackedColorPairSign432 N v hJ hOld

end
end Paper
#print axioms Paper.actualPortRealPairCongruenceInverse432
#print axioms Paper.actualPortPackedColorPairNative432
#print axioms Paper.actualPortPackedColorPairSign432

#print axioms Paper.actualPortPackedColorPairActualSign432
