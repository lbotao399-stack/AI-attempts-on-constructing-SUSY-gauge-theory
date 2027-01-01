import ActualPortEmuPhysicalGenerator432
/-! The root physical-to-original sigma function is literally the
composition of two exterior algebra maps. Expose its algebra laws
without unfolding the genuine color/Single reindex at its clients. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 800000

theorem actualPortPhysicalSigmaSum432(N:Side){ι:Type*}[Fintype ι](F:ι→actualPortGrass432 (Tx N (Fin 3))):
    actualPortPhysicalToOriginalSigma432 N (∑i,F i)=∑i,actualPortPhysicalToOriginalSigma432 N (F i):=by
  unfold actualPortPhysicalToOriginalSigma432
  simp only [map_sum]

theorem actualPortPhysicalSigmaSmul432(N:Side)(c:ℂ)(O:actualPortGrass432 (Tx N (Fin 3))):
    actualPortPhysicalToOriginalSigma432 N (c•O)=c•actualPortPhysicalToOriginalSigma432 N O:=by
  unfold actualPortPhysicalToOriginalSigma432
  simp only [map_smul]

theorem actualPortPhysicalSigmaMul432(N:Side)(O V:actualPortGrass432 (Tx N (Fin 3))):
    actualPortPhysicalToOriginalSigma432 N (O*V)=actualPortPhysicalToOriginalSigma432 N O*
      actualPortPhysicalToOriginalSigma432 N V:=by
  unfold actualPortPhysicalToOriginalSigma432
  simp only [map_mul]

theorem actualPortPhysicalSigmaSub432(N:Side)(O V:actualPortGrass432 (Tx N (Fin 3))):
    actualPortPhysicalToOriginalSigma432 N (O-V)=actualPortPhysicalToOriginalSigma432 N O-
      actualPortPhysicalToOriginalSigma432 N V:=by
  unfold actualPortPhysicalToOriginalSigma432
  simp only [map_sub]

theorem actualPortPhysicalSigmaNsmul432(N:Side)(c:ℕ)(O:actualPortGrass432 (Tx N (Fin 3))):
    actualPortPhysicalToOriginalSigma432 N (c•O)=c•actualPortPhysicalToOriginalSigma432 N O:=by
  unfold actualPortPhysicalToOriginalSigma432
  simp only [map_nsmul]

theorem actualPortPhysicalSigmaOne432(N:Side):actualPortPhysicalToOriginalSigma432 N 1=1:=by
  unfold actualPortPhysicalToOriginalSigma432
  simp only [map_one]
end
end Paper
#print axioms Paper.actualPortPhysicalSigmaSum432
#print axioms Paper.actualPortPhysicalSigmaSmul432
#print axioms Paper.actualPortPhysicalSigmaMul432
#print axioms Paper.actualPortPhysicalSigmaSub432
#print axioms Paper.actualPortPhysicalSigmaNsmul432
#print axioms Paper.actualPortPhysicalSigmaOne432
