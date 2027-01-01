import ActualPortNativeHermitianPair432
import ActualPortHermitianPairCongruence432
import ActualPortMajoranaFieldBerezin432
import ActualPortTargetProperShapeHeat432
/-! Actual physical real-color doubled target H transpose pairing.
The native Cfield is constant in SU2, and the exact phase-corrected
Majorana basis is used for congruence, not arbitrary real basis.
Works for every raw U, without a Safe/Wilson gap assumption. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators Kronecker
noncomputable section
set_option maxHeartbeats 900000

theorem actualPortMajoranaSpinJCongruence432(N:Side)(v:Site N→Vect):
    (actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ *
      spin N (Fin 3) spinJ * (actualPortColorChange432 N actualPortMajoranaColorUnit432).val=
      actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (Cfield v):=by
  rw [actualPortNativeCfieldReindex432]
  change (actualPortMajoranaFieldRaw432 N)ᵀ* spin N (Fin 3) spinJ *
      actualPortMajoranaFieldRaw432 N=_
  unfold actualPortMajoranaFieldRaw432 spin
  simp only [jump_replicate,←Matrix.kroneckerMap_transpose,transpose_one,op_kron_mul,one_mul,mul_one]
  rw [actualPortAdjointLightMajoranaIntertwinerPair432]

theorem actualPortTargetHermitianPairTranspose432 {N:Side}(U:Bkg (More N))(d:Site N)
    (v:Site N→Vect)(hv:∀x,‖v x‖=1):
    (actualPortTargetFineH432 d (actualPortNativeGaugeField432 U))ᵀ*spin N (Fin 3) spinJ=
      spin N (Fin 3) spinJ*(actualPortTargetFineH432 d (actualPortNativeGaugeField432 U)):=by
  let H:=(frame matter (links U) d).H
  let R:=actualIndexReindex432 (actualPortMatterFieldEquiv432 N)
  let P:=actualPortColorChange432 N actualPortMajoranaColorUnit432
  have h0:Hᵀ*Cfield v=Cfield v*H:=actualPortNativeHermitianPairTranspose432 N d (links U) v hv
  have ht:R (Hᵀ)=(R H)ᵀ:=by ext i j;rfl
  have hr:(R H)ᵀ*R (Cfield v)=R (Cfield v)*R H:=by
    rw [←ht,←map_mul,←map_mul,h0]
  have hh:twist P (R H)=actualPortTargetFineH432 d (actualPortNativeGaugeField432 U):=by
    unfold actualPortTargetFineH432
    rw [actualPortTargetMatrixFineFrame432]
    change twist (actualPortColorChange432 N actualPortMajoranaColorUnit432)
      (actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (frame matter (links U) d).H)=_
    rw [actualPortMajoranaFieldTwist432,actualPortMatterHermitianReindex432]
    exact actualPortColorChangeHermitian432 actualPortColorPauliUnitary432
      actualPortSymmetricSquareHom432 actualPortRealColorHom432 (fun g=>rfl) (links U) d
  rw [←hh]
  exact actualPortHermitianPairCongruence432 P (R H) (spin N (Fin 3) spinJ) (R (Cfield v))
    (actualPortMajoranaSpinJCongruence432 N v) hr
end
end Paper
#print axioms Paper.actualPortMajoranaSpinJCongruence432
#print axioms Paper.actualPortTargetHermitianPairTranspose432
