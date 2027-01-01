import ActualOldUncutPhysicalAliasWaveCoreUnified432
import ActualOldUncutPhysicalMNActualPairsRetryUnified432

/-! Cross Gram between the literal physical M_f column and one
actual fine-potential positive J_f d1 alias wave. No stationary A0
substitution. Whole cell orthogonality leaves exactly one
L^4, which cancels corrected T's L^-4. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps

theorem actualOldCellAliasOnePair432(hNM:N.val=step.L*M.val)
    (a b:HistAlias M.val)(u v:HistDoubledTwo)(l:HistAlias step.L)(z:ℂ):
    (∑x:Site N.val,star (actualOldNativeCellMode432 step.L step.hL a
      (actualOldMfCellAmplitude432 S step row a u v) x)*
      (actualOldNativePeriodicWave432
        (actualOldFineAliasIndex432 (M:=M) step.L (actualPhysicalCenteredMeshIndex432 M b) l) x*z))=
      if a=b then (M.val:ℂ)^4*(step.L:ℂ)^4*
        (star (actualOldMfAmplitude432 S step row a u v l)*z) else 0:=by
  simp_rw [actualOldFineAliasNativeWave432 step.L step.hL hNM]
  have hmode:∀x:Site N.val,
    (actualPhysicalCenteredMeshWave432 M (actualPhysicalCenteredMeshIndex432 M b) 0
      (nativeCenteredParent step.L x)*
      Complex.exp (Complex.I*(∑i,histAliasMomentum step.L (actualOldMeshP432 b) l i*
        (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x) i:ℂ))))*z=
    actualOldNativeCellMode432 step.L step.hL b
      (fun r=>actualAliasPhysicalPhase432 step.L (actualOldMeshP432 b) l r*z) x:=by
    intro x
    unfold actualOldNativeCellMode432 actualOldNativeDFT432 actualOldNativePeriodicWave432
      actualAliasPhysicalPhase432 actualCenteredMidResidue
    have hp:toNativeSite ((actualOldNativeSiteEquiv432 M).symm (nativeCenteredParent step.L x))=nativeCenteredParent step.L x:=
      (actualOldNativeSiteEquiv432 M).apply_symm_apply _
    rw [hp]
    push_cast
    have hc:(((step.L-1:ℕ):ℤ)/2:ℤ)=(((step.L-1)/2:ℕ):ℤ):=(Int.natCast_ediv _ _).symm
    have hcC:((((step.L-1:ℕ):ℤ)/2:ℤ):ℂ)=(((step.L-1)/2:ℕ):ℂ):=by
      simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ℂ)) hc
    simp_rw [hcC]
    ring
  unfold actualOldMeshP432 at hmode
  simp_rw [hmode]
  rw [actualOldNativeCellModePair432 step.L step.hL hNM]
  by_cases hab:a=b
  · subst b
    simp only [if_true]
    have hz:∀r:MidResidue step.L,actualAliasPhysicalPhase432 step.L (actualOldMeshP432 a) l r*z=
      ∑k:HistAlias step.L,actualAliasPhysicalPhase432 step.L (actualOldMeshP432 a) k r*
        (if k=l then z else 0):=by intro r; simp
    unfold actualOldMeshP432 at hz
    simp_rw [actualOldMfCellAmplitudeAlias432,hz]
    rw [actualOldAliasCellGram432 step.L step.hL (actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a))]
    simp
    ring
  · simp [hab]

def actualOldFineJAmplitude432(a:HistAlias M.val)(l:HistAlias step.L)
    (w:Fin 4×Fin 3→ℂ)(u:HistDoubledTwo)(c:Fin 3):ℂ:=
  let k:=histAliasMomentum step.L (actualOldMeshP432 a) l
  ∑i:Fin 4,(actualJSymbol S row.σfine row.cdfine row.fineRoot k*histD1 k) u i*w (i,c)

def actualOldFineLinearAliasRow432(a:HistAlias M.val)(l:HistAlias step.L)
    (w:Fin 4×Fin 3→ℂ)(f:FC F):ℂ:=
  actualOldNativePeriodicWave432
    (actualOldFineAliasIndex432 (M:=M) step.L (actualPhysicalCenteredMeshIndex432 M a) l) f.1.1*
      actualOldFineJAmplitude432 steps step row a l w
        (registeredDoubledFace f.1.2 f.2.1) f.2.2


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldCellAliasOnePair432
