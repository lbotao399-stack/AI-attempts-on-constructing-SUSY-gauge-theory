import ActualOldUncutPhysicalMNWaveActionCoreUnified432
import ActualOldUncutPhysicalCellAliasGramCore432

/-! Exact mixed physical inner product, with two genuine momentum
labels and no extra alias or physical-site count. This is the
literal input to the corrected full M/N Gram. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeDFTConj432(N:ℕ+)(a:HistAlias N.val)(x:Site N.val):
    star (actualOldNativeDFT432 N a x)=(actualOldNativeDFT432 N a x)⁻¹:=by
  rw [Complex.star_def,Complex.inv_def,Complex.normSq_eq_norm_sq]
  unfold actualOldNativeDFT432
  rw [actualOldNativeWaveNorm432]
  norm_num

theorem actualOldNativeDFTInner432(N:ℕ+)(a b:HistAlias N.val):
    (∑x:Site N.val,star (actualOldNativeDFT432 N a x)*actualOldNativeDFT432 N b x)=
      if a=b then (N.val:ℂ)^4 else 0:=by
  simp_rw [actualOldNativeDFTConj432]
  have hcomm:(∑x:Site N.val,(actualOldNativeDFT432 N a x)⁻¹*actualOldNativeDFT432 N b x)=∑x:Site N.val,actualOldNativeDFT432 N b x*(actualOldNativeDFT432 N a x)⁻¹:=by
    apply Finset.sum_congr rfl; intro x _; exact mul_comm _ _
  rw [hcomm]
  simpa [eq_comm] using actualOldNativeDFTRowOrth432 N b a

def actualOldNativeCellMode432 (L:ℕ)(hL:0<L)
    (a:HistAlias M.val)(f:MidResidue L→ℂ)(x:Site N.val):ℂ:=
  actualOldNativeDFT432 M a
    ((actualOldNativeSiteEquiv432 M).symm (nativeCenteredParent L x))*
      f (registeredResidue L hL x)

theorem actualOldNativeCellModePair432 (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (a b:HistAlias M.val)(f g:MidResidue L→ℂ):
    (∑x:Site N.val,star (actualOldNativeCellMode432 L hL a f x)*
      actualOldNativeCellMode432 L hL b g x)=
      (if a=b then (M.val:ℂ)^4 else 0)*
        (∑r:MidResidue L,star (f r)*g r):=by
  unfold actualOldNativeCellMode432
  simp only [star_mul]
  rw [show (∑x:Site N.val,star (f (registeredResidue L hL x))*star (actualOldNativeDFT432 M a
      ((actualOldNativeSiteEquiv432 M).symm (nativeCenteredParent L x)))*
      (actualOldNativeDFT432 M b ((actualOldNativeSiteEquiv432 M).symm
        (nativeCenteredParent L x))*g (registeredResidue L hL x)))=
      ∑x:Site N.val,(star (actualOldNativeDFT432 M a
      ((actualOldNativeSiteEquiv432 M).symm (nativeCenteredParent L x)))*
      actualOldNativeDFT432 M b ((actualOldNativeSiteEquiv432 M).symm (nativeCenteredParent L x)))*
      (star (f (registeredResidue L hL x))*g (registeredResidue L hL x)) by
        apply Finset.sum_congr rfl;intro x _;ring]
  rw [actualOldUncutPhysicalCellSum432 L hL hNM (fun y r=>(star (actualOldNativeDFT432 M a y)*actualOldNativeDFT432 M b y)*(star (f r)*g r))]
  simp_rw [←Finset.mul_sum,←Finset.sum_mul,actualOldNativeDFTInner432]

def actualOldMfAmplitude432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(a:HistAlias M.val)(u v:HistDoubledTwo)
    (l:HistAlias step.L):ℂ:=
  actualOrdinaryMf S step row (fun i=>(actualPhysicalMeshMomentum432 M
      (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)) l u v

def actualOldMfCellAmplitude432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(a:HistAlias M.val)(u v:HistDoubledTwo)
    (r:MidResidue step.L):ℂ:=
  actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r)
    (fun i=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)) u v

theorem actualOldMfCellAmplitudeAlias432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(a:HistAlias M.val)(u v:HistDoubledTwo)
    (r:MidResidue step.L):
    actualOldMfCellAmplitude432 S step row a u v r=
      ∑l:HistAlias step.L,actualAliasPhysicalPhase432 step.L
        (fun i=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)) l r*
        actualOldMfAmplitude432 S step row a u v l:=by
  unfold actualOldMfCellAmplitude432 actualOrdinaryMfCell
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  unfold actualOldMfAmplitude432 actualAliasPhysicalPhase432 actualCenteredMidResidue
  push_cast
  rfl

theorem actualOldPhysicalMixedModePair432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hNM:N.val=step.L*M.val)
    (a b:HistAlias M.val)(u v w:HistDoubledTwo):
    (∑x:Site N.val,star (actualOldNativeCellMode432 step.L step.hL a
      (actualOldMfCellAmplitude432 S step row a u v) x)*
      actualOldNativeCellMode432 step.L step.hL b
        (actualOldMfCellAmplitude432 S step row b u w) x)=
      if a=b then (M.val:ℂ)^4*(step.L:ℂ)^4*
        (∑l:HistAlias step.L,star (actualOldMfAmplitude432 S step row a u v l)*
          actualOldMfAmplitude432 S step row a u w l) else 0:=by
  rw [actualOldNativeCellModePair432 step.L step.hL hNM]
  by_cases hab:a=b
  · subst b
    simp only [if_true]
    simp_rw [actualOldMfCellAmplitudeAlias432]
    rw [actualOldAliasCellGram432 step.L step.hL (actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a))]
    ring_nf
  · simp [hab]

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldPhysicalMixedModePair432
