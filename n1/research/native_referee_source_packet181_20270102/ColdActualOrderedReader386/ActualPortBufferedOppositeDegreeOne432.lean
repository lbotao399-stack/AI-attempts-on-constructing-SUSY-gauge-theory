import ActualPortBufferedPastDegreeOne432
import ActualPortBufferedOppositeSum432
/-! Same opposite plane old theta and target theta extend from
actual strict-past elementary generators to their linear span.
The two anti-linear operations are paired, so no coefficient
phase is postulated. -/
namespace Paper
open YM YM.CF YM.CF.Buffered YM.CF.Scroll YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Phase YM.CF.Spire YM.CF.Reed YM.CF.Rush YM.Lattice Matrix Finset Complex
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 850000
variable {m B:Side}
local notation "N" => CSide m B
variable [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
theorem actualPortBufferedPhysicalReaderZero432(X:Sheen m B)(d:Site N):
    actualPortBufferedPhysicalAntiReader432 X d 0=0:=by
  unfold actualPortBufferedPhysicalAntiReader432 actualPortPhysicalToOriginalSigma432 actualPortOriginalAntiReader432
  simp
theorem actualPortBufferedOppositeDegreeOne432(X:Sheen m B)
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(O:actualPortGrass432 (Tx N (Fin 3)))
    (hO:O∈actualPortBufferedPastDegreeOne432 N):
    let d:Site N:=fun _=>(((N).val/2:ℕ):ZMod (N).val)
    theta (prepU (plane 3 ((N).val:ℤ)) (YM.CF.Fixed.pinSpin 3) inert N)
      (actualPortBufferedPhysicalAntiReader432 X d O)=
      (-Complex.I) • actualPortBufferedPhysicalAntiReader432 X d (θ O) :=by
  intro d
  induction hO using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨⟨x,b,a⟩,hx,rfl⟩
    have hv:(N).val/2<(x 3).val:=by
      by_contra! hc
      exact (not_lt_of_ge ((x 3).valMinAbs_nonneg_iff.mpr hc)) hx
    exact actualPortBufferedOppositeGen432 X x b a (Or.inl hv) h
  | zero=>rw [actualPortTargetMirrorZero432 h,actualPortBufferedPhysicalReaderZero432,theta_zero,smul_zero]
  | add O Q hO hQ ihO ihQ =>
    rw [actualPortBufferedPhysicalReaderAdd432,theta_add,ihO,ihQ,h.add,actualPortBufferedPhysicalReaderAdd432,smul_add]
  | smul c O hO ih =>
    rw [actualPortBufferedPhysicalReaderSmul432,theta_smul,star_star,ih,h.smul,actualPortBufferedPhysicalReaderSmul432,star_star,smul_comm]
end
end Paper
#print axioms Paper.actualPortBufferedOppositeDegreeOne432
