import ActualPortBufferedOppositeWord432
/-! Literal finite homogeneous word sums, with repeated terms and
complex coefficients retained. Two anti-linear reader and mirror
maps make the coefficient linear exactly once. No independent
phase or per-word parity assignment beyond the fixed degree. -/
namespace Paper
open YM YM.CF YM.CF.Buffered YM.CF.Scroll YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Phase YM.CF.Spire YM.CF.Reed YM.CF.Rush YM.Lattice Matrix Finset Complex
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 900000
variable {m B:Side}
local notation "N" => CSide m B
variable [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
theorem actualPortBufferedPhysicalReaderAdd432(X:Sheen m B)(d:Site N)
    (O Q:actualPortGrass432 (Tx N (Fin 3))):
    actualPortBufferedPhysicalAntiReader432 X d (O+Q)=
      actualPortBufferedPhysicalAntiReader432 X d O+actualPortBufferedPhysicalAntiReader432 X d Q:=by
  unfold actualPortBufferedPhysicalAntiReader432 actualPortPhysicalToOriginalSigma432 actualPortOriginalAntiReader432
  simp only [map_add,cc_add]
theorem actualPortBufferedOppositeSum432 {I:Type*}[Fintype I](X:Sheen m B)
    (w:I→List (Tx N (Fin 3)))(c:I→ℂ)(b:Bool)
    (hb:∀i,decide ((w i).length%2=1)=b)
    (hw:∀ i,∀ q∈w i,(N).val/2<(q.1 3).val∨(N).val/2<((YM.CF.Fixed.partnerSite N 3 q.1) 3).val)
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ):
    let d:Site N:=fun _=>(((N).val/2:ℕ):ZMod (N).val)
    Reed.reverseW (prepU (plane 3 ((N).val:ℤ)) (YM.CF.Fixed.pinSpin 3) inert N) b
      (actualPortBufferedPhysicalAntiReader432 X d (∑i,c i • ((w i).map actualPortGrassGen432).prod)) =
      actualPortBufferedPhysicalAntiReader432 X d (θ (∑i,c i • ((w i).map actualPortGrassGen432).prod)):=by
  intro d
  have hrs (f:I→actualPortGrass432 (Tx N (Fin 3))):
      actualPortBufferedPhysicalAntiReader432 X d (∑i,f i)=
        ∑i,actualPortBufferedPhysicalAntiReader432 X d (f i):=by
    classical
    induction (Finset.univ:Finset I) using Finset.induction_on with
    | empty=>simp [actualPortBufferedPhysicalAntiReader432,actualPortPhysicalToOriginalSigma432,actualPortOriginalAntiReader432]
    | @insert i t hi ih =>rw [Finset.sum_insert hi,Finset.sum_insert hi,actualPortBufferedPhysicalReaderAdd432,ih]
  rw [hrs,actualPortTargetMirrorSum432 h,hrs]
  unfold Reed.reverseW
  rw [theta_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h.smul,actualPortBufferedPhysicalReaderSmul432,actualPortBufferedPhysicalReaderSmul432,theta_smul,star_star,smul_comm]
  have hh:=actualPortBufferedOppositeWord432 X (w i) (hw i) h
  dsimp only at hh
  rw [hb i] at hh
  exact congrArg (fun v=>c i • v) hh
end
end Paper
#print axioms Paper.actualPortBufferedPhysicalReaderAdd432
#print axioms Paper.actualPortBufferedOppositeSum432
