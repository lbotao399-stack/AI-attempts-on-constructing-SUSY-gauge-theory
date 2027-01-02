import ActualPortTargetMirrorSeam432
import ActualPortAuxMixedBlockNormalized432
import ActualPortAuxBlockSecondIntegral432
import ActualPortGrassExteriorReindex432
import Mathlib.Data.ZMod.ValMinAbs
/-! Actual target charge is site-diagonal. Its auxiliary Gaussian can
therefore be contracted separately on the strict past and its actual
complement (including odd-period boundary cells). The same full
fixed auxiliary reference is used, not two arbitrary phases. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 800000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]

def actualPortAuxPastIdx432(i:Tx N (Fin 3)):Prop:=(i.1 3).valMinAbs<0
abbrev ActualPortAuxPast432 (N:Side):= {i:Tx N (Fin 3)//actualPortAuxPastIdx432 i}
abbrev ActualPortAuxOther432 (N:Side):= {i:Tx N (Fin 3)//¬actualPortAuxPastIdx432 i}
local instance (i:Tx N (Fin 3)):Decidable (actualPortAuxPastIdx432 i):=by
  unfold actualPortAuxPastIdx432
  infer_instance
variable [LinearOrder (ActualPortAuxPast432 N⊕ActualPortAuxOther432 N)]

def actualPortAuxPastSplit432(N:Side):
    Tx N (Fin 3)≃ActualPortAuxPast432 N⊕ActualPortAuxOther432 N:=
  (Equiv.sumCompl actualPortAuxPastIdx432).symm

def actualPortAuxPastCharge432(N:Side):Op (ActualPortAuxPast432 N):=
  fun i j=> -actualPortAuxPhysicalCharge432 N i.1 j.1
def actualPortAuxOtherCharge432(N:Side):Op (ActualPortAuxOther432 N):=
  fun i j=> -actualPortAuxPhysicalCharge432 N i.1 j.1

theorem actualPortAuxPastChargeCrossZero432(i:ActualPortAuxPast432 N)(j:ActualPortAuxOther432 N):
    actualPortAuxPhysicalCharge432 N i.1 j.1=0∧
    actualPortAuxPhysicalCharge432 N j.1 i.1=0:=by
  have h:i.1.1≠j.1.1:=by
    intro h
    apply j.2
    unfold actualPortAuxPastIdx432 at *
    rw [←h]
    exact i.2
  simp [actualPortAuxPhysicalCharge432,spin,jump_apply,h,Ne.symm h]

theorem actualPortAuxPastChargeSplit432:
    (fun i j:ActualPortAuxPast432 N⊕ActualPortAuxOther432 N=>
      -actualPortAuxPhysicalCharge432 N ((actualPortAuxPastSplit432 N).symm i)
        ((actualPortAuxPastSplit432 N).symm j))=
      fromBlocks (actualPortAuxPastCharge432 N) 0 0 (actualPortAuxOtherCharge432 N):=by
  ext i j
  cases i with
  | inl i=>
    cases j with
    | inl j=>rfl
    | inr j=>simp [actualPortAuxPastSplit432,(actualPortAuxPastChargeCrossZero432 i j).1]
  | inr i=>
    cases j with
    | inl j=>simp [actualPortAuxPastSplit432,(actualPortAuxPastChargeCrossZero432 j i).2]
    | inr j=>rfl

theorem actualPortAuxPastReferenceNormalized432(X:actualPortGrass432 (ActualPortAuxPast432 N))
    (Y:actualPortGrass432 (ActualPortAuxOther432 N)):
    actualPortBerezinLight432 (actualPortGrassGaussian432 (-actualPortAuxPhysicalCharge432 N)*
      actualPortExteriorReindex432 (actualPortAuxPastSplit432 N).symm
        (actualPortAuxFirstAlgMixed432 X*actualPortAuxSecondAlgMixed432 Y))/
      actualPortBerezinLight432 (actualPortGrassGaussian432 (-actualPortAuxPhysicalCharge432 N))=
      (actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxPastCharge432 N)*X)/
        actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxPastCharge432 N)))*
      (actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxOtherCharge432 N)*Y)/
        actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxOtherCharge432 N))):=by
  let e:=actualPortAuxPastSplit432 N
  obtain ⟨κ,hκ,h⟩:=actualPortBerezinReindexNonzeroScalar432 e
  let G:=actualPortGrassGaussian432 (-actualPortAuxPhysicalCharge432 N)
  have hg:actualPortExteriorReindex432 e G=
      actualPortGrassGaussian432 (fromBlocks (actualPortAuxPastCharge432 N) 0 0 (actualPortAuxOtherCharge432 N)):=by
    unfold G
    rw [actualPortExteriorReindexGaussian432]
    congr 1
    exact actualPortAuxPastChargeSplit432 (N:=N)
  have hd:=h G
  rw [hg] at hd
  have hfull:actualPortBerezinLight432 (actualPortGrassGaussian432
      (fromBlocks (actualPortAuxPastCharge432 N) 0 0 (actualPortAuxOtherCharge432 N)))≠0:=by
    rw [hd]
    exact mul_ne_zero hκ (actualPortAuxNegativePhysicalReference432 (N:=N))
  let F:=actualPortAuxFirstAlgMixed432 X*actualPortAuxSecondAlgMixed432 Y
  have hn:=h (G*actualPortExteriorReindex432 e.symm F)
  rw [map_mul,hg,show actualPortExteriorReindex432 e (actualPortExteriorReindex432 e.symm F)=F from actualPortExteriorReindexInverse432 e.symm F] at hn
  have hr:=actualPortAuxMixedBlockNormalized432 (actualPortAuxPastCharge432 N)
    (actualPortAuxOtherCharge432 N) hfull X Y
  change actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks (actualPortAuxPastCharge432 N)
      0 0 (actualPortAuxOtherCharge432 N))*F)/_= _ at hr
  rw [hn,hd,mul_div_mul_left _ _ hκ] at hr
  exact hr

theorem actualPortAuxPastGeneratorSplit432(i:ActualPortAuxPast432 N):
    actualPortExteriorReindex432 (actualPortAuxPastSplit432 N)
      (actualPortGrassGen432 i.1)=actualPortAuxFirstAlgMixed432 (actualPortGrassGen432 i):=by
  rw [actualPortExteriorReindexGen432,actualPortAuxFirstGenMixed432]
  simp [actualPortAuxPastSplit432]

theorem actualPortAuxOtherGeneratorSplit432(i:ActualPortAuxOther432 N):
    actualPortExteriorReindex432 (actualPortAuxPastSplit432 N)
      (actualPortGrassGen432 i.1)=actualPortAuxSecondAlgMixed432 (actualPortGrassGen432 i):=by
  rw [actualPortExteriorReindexGen432,actualPortAuxSecondGenMixed432]
  simp [actualPortAuxPastSplit432]

theorem actualPortAuxMirrorPastOther432 (x:Site N)(h:(x 3).valMinAbs<0):
    0≤((Function.update x 3 (-1-x 3)) 3).valMinAbs:=by
  have hv:N.val/2<(x 3).val:=by
    by_contra! h'
    exact (not_lt_of_ge ((ZMod.valMinAbs_nonneg_iff (x 3)).mpr h')) h
  apply (ZMod.valMinAbs_nonneg_iff _).mpr
  simp only [Function.update_self,actualPortTargetMirrorVal432]
  have ht:=ZMod.val_lt (x 3)
  omega

theorem actualPortAuxPastReflectedGenOther432(i:ActualPortAuxPast432 N)(b:SpinIdx):
    ¬actualPortAuxPastIdx432 ((Function.update i.1.1 3 (-1-i.1.1 3)),b,i.1.2.2):=by
  apply not_lt_of_ge
  exact actualPortAuxMirrorPastOther432 i.1.1 i.2

end
end Paper
#print axioms Paper.actualPortAuxPastChargeSplit432
#print axioms Paper.actualPortAuxPastReferenceNormalized432
#print axioms Paper.actualPortAuxPastGeneratorSplit432
#print axioms Paper.actualPortAuxOtherGeneratorSplit432

#print axioms Paper.actualPortAuxMirrorPastOther432
#print axioms Paper.actualPortAuxPastReflectedGenOther432
