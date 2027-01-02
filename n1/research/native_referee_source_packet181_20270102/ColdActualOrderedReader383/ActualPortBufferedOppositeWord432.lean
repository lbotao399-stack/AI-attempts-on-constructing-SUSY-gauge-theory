import ActualPortBufferedOppositeGen432
import ActualPortTargetMirrorWordReversal432
/-! Same actual opposite-plane old word and reversing target mirror.
The original chord and exterior order reversal cancel the true AP lift.
No new scalar phase chosen for an individual word. -/
namespace Paper
open YM YM.CF YM.CF.Buffered YM.CF.Scroll YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Phase YM.CF.Spire YM.CF.Reed YM.CF.Rush YM.Lattice Matrix Finset Complex
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {m B:Side}
local notation "N" => CSide m B
variable [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
theorem actualPortBufferedPhysicalReaderOne432(X:Sheen m B)(d:Site N):
    actualPortBufferedPhysicalAntiReader432 X d 1=1:=by
  unfold actualPortBufferedPhysicalAntiReader432 actualPortPhysicalToOriginalSigma432
  simp [actualPortOriginalAntiReader432]
theorem actualPortTargetMirrorDegreePhase432
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(w:List (Tx N (Fin 3))):
    actualPortReflectDegreeChord432 w.length •
      (w.map fun i=>Complex.I • θ (actualPortGrassGen432 i)).prod =
      θ ((w.map actualPortGrassGen432).prod):=by
  have hp (l:List (Tx N (Fin 3))):
      (l.map fun i=>Complex.I • θ (actualPortGrassGen432 i)).prod=
      Complex.I^l.length • (l.map fun i=>θ (actualPortGrassGen432 i)).prod:=by
    induction l with
    | nil=>simp
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,ih,smul_mul_smul_comm,pow_succ]
      rw [mul_comm]
  rw [hp,smul_smul,actualPortReflectDegreePhase432,actualPortTargetMirrorOrderedPhase432 h]
theorem actualPortBufferedOppositeWord432 (X:Sheen m B)
    (w:List (Tx N (Fin 3)))
    (hw:∀ i∈w,(N).val/2<(i.1 3).val∨(N).val/2<((YM.CF.Fixed.partnerSite N 3 i.1) 3).val)
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ):
    let d:Site N:=fun _=>(((N).val/2:ℕ):ZMod (N).val)
    Reed.reverseW (prepU (plane 3 ((N).val:ℤ)) (YM.CF.Fixed.pinSpin 3) inert N)
      (decide (w.length%2=1))
      (actualPortBufferedPhysicalAntiReader432 X d ((w.map actualPortGrassGen432).prod)) =
      actualPortBufferedPhysicalAntiReader432 X d (θ ((w.map actualPortGrassGen432).prod)):=by
  intro d
  have hc (v:List (Tx N (Fin 3))) (hv:∀i∈v,(N).val/2<(i.1 3).val∨(N).val/2<((YM.CF.Fixed.partnerSite N 3 i.1) 3).val):
      theta (prepU (plane 3 ((N).val:ℤ)) (YM.CF.Fixed.pinSpin 3) inert N)
       (actualPortBufferedPhysicalAntiReader432 X d ((v.map actualPortGrassGen432).prod))=
       actualPortBufferedPhysicalAntiReader432 X d ((v.map fun i=>Complex.I • θ (actualPortGrassGen432 i)).prod):=by
    induction v with
    | nil=>simp only [List.map_nil,List.prod_nil,actualPortBufferedPhysicalReaderOne432,theta_one]
    | cons i v ih =>
      simp only [List.map_cons,List.prod_cons,actualPortBufferedPhysicalReaderMul432,theta_mul]
      rw [ih (by intro j hj;exact hv j (List.mem_cons_of_mem i hj)),
        actualPortBufferedOppositeGen432 X i.1 i.2.1 i.2.2 (hv i (List.mem_cons_self ..)) h,
        actualPortBufferedPhysicalReaderSmul432,show star (Complex.I:ℂ)= -Complex.I from Complex.conj_I]
  unfold Reed.reverseW
  rw [hc w hw,←star_star (Reflect.chord (decide (w.length%2=1))),←actualPortBufferedPhysicalReaderSmul432]
  change actualPortBufferedPhysicalAntiReader432 X d
      (actualPortReflectDegreeChord432 w.length • (w.map fun i=>Complex.I • θ (actualPortGrassGen432 i)).prod)=_
  rw [actualPortTargetMirrorDegreePhase432 h]
end
end Paper
#print axioms Paper.actualPortBufferedPhysicalReaderOne432
#print axioms Paper.actualPortTargetMirrorDegreePhase432
#print axioms Paper.actualPortBufferedOppositeWord432
