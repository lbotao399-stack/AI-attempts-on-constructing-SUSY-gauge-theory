import OriginalActualEnergyOccurrence851
namespace XuGap.ActualSixPhysicalRows851
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq C]
variable (D E:Rows F B C K)
-- In original registeredOrdinaryInput only raw U/Q vary on a fixed held
-- Gaussian chart; all copied/held kernels and coarse carry are fixed.
structure ActualOldNativeHeldFixedSixRows432 (D E:Rows F B C K):Prop where
  hcd:D.cd=E.cd
  hbf:D.bf=E.bf
  ht:D.t=E.t
  hκ:D.κ=E.κ
  hcdc:D.cdc=E.cdc
  hbc:D.bc=E.bc
  htc:D.tc=E.tc
  hrc:D.rc=E.rc
  hmaskc:D.maskc=E.maskc
  hcoarse:D.coarse=E.coarse
  hM:D.M=E.M
  hN:D.N=E.N
variable (h:ActualOldNativeHeldFixedSixRows432 D E)
include h in
theorem actualOldNativeHeldCarryFixed432:carry D=carry E:=by
  simp only [carry,h.htc,h.hrc,h.hmaskc,h.hcoarse]
include h in
theorem actualOldNativeHeldPullFixed432:pull D=pull E:=by
  simp only [pull,h.hM,actualOldNativeHeldCarryFixed432 D E h]
include h in
theorem actualOldNativeHeldComplFixed432:compl D=compl E:=by
  simp only [compl,h.hN,actualOldNativeHeldCarryFixed432 D E h]

include h in
theorem actualOldNativeHeldFineEnergyReadEq432(p:F)
    (hr:D.r p=E.r p)(hm:D.mask p=E.mask p)
    (hf:∀i c,D.fine (p,i,c)=E.fine (p,i,c)):
    fineEnergy D p=fineEnergy E p:=by
  simp only [fineEnergy,fineBase,hr,hm,hf,h.hcd,h.hbf,h.ht,
    actualOldNativeHeldPullFixed432 D E h]

include h in
theorem actualOldNativeHeldNoiseEnergyReadEq432(b:B)
    (hr:D.n b=E.n b)(hf:∀c,D.noise (b,c)=E.noise (b,c)):
    noiseEnergy D b=noiseEnergy E b:=by
  simp only [noiseEnergy,noiseBase,hr,hf,h.hκ,actualOldNativeHeldPullFixed432 D E h]

include h in
theorem actualOldNativeHeldCoarseEnergyReadEq432(q:C):
    coarseEnergy D q=coarseEnergy E q:=by
  simp only [coarseEnergy,coarseBase,h.hcdc,h.hbc,h.htc,h.hrc,h.hmaskc,h.hcoarse,
    actualOldNativeHeldCarryFixed432 D E h]

include h in
theorem actualOldNativeHeldComplementEnergyReadEq432(k:K):
    complementEnergy D k=complementEnergy E k:=by
  simp only [complementEnergy,actualOldNativeHeldComplFixed432 D E h]

include h in
theorem actualOldNativeHeldDefectEnergyReadEq432(q:C):
    defectEnergy D q=defectEnergy E q:=by
  simp only [defectEnergy,defectMatrix,h.hM,h.hN,actualOldNativeHeldCarryFixed432 D E h]

include h in
theorem actualOldNativeHeldMismatchEnergyReadEq432(q:C)
    (pot:InputRow F B→Prop)
    (hZero:∀a i c,¬pot a→D.M a (q,i,c)=0)
    (hRead:∀a,pot a→eAll D a=eAll E a):
    mismatchEnergy D q=mismatchEnergy E q:=by
  classical
  unfold mismatchEnergy
  simp only [h.hcoarse,actualOldNativeHeldCarryFixed432 D E h]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro c hc
  have he:(D.Mᵀ *ᵥ eAll D) (q,i,c)=(E.Mᵀ *ᵥ eAll E) (q,i,c):=by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hP:pot a
    · rw [h.hM,hRead a hP]
    · have hz:=hZero a i c hP
      simp [Matrix.transpose_apply,hz,←h.hM]
  rw [he]
end
end XuGap.ActualSixPhysicalRows851
#print axioms XuGap.ActualSixPhysicalRows851.actualOldNativeHeldFineEnergyReadEq432
#print axioms XuGap.ActualSixPhysicalRows851.actualOldNativeHeldNoiseEnergyReadEq432
#print axioms XuGap.ActualSixPhysicalRows851.actualOldNativeHeldCoarseEnergyReadEq432
#print axioms XuGap.ActualSixPhysicalRows851.actualOldNativeHeldComplementEnergyReadEq432
#print axioms XuGap.ActualSixPhysicalRows851.actualOldNativeHeldDefectEnergyReadEq432
#print axioms XuGap.ActualSixPhysicalRows851.actualOldNativeHeldMismatchEnergyReadEq432
