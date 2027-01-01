import Step05ActualNativeA0AdmittedModeRead432
import Step05ActualNativeJointAnchor432
import ActualOldNativeParentPathLipschitzRebound432
import Step05ActualNativeRectangleParentMember432

/-! Literal old A0 as a physical joint-tangent × coarse-source
kernel retaining every integer cover displacement. It reads the
same centered registered residue and actual coarse endpoint as
the original stationary tangent, including the zero frame block. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance a0KernelN:NeZero N.val:=⟨N.ne_zero⟩
local instance a0KernelM:NeZero M.val:=⟨M.ne_zero⟩
local instance a0KernelMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y" => RawTopOriginalJointTangent432 N M
local notation "Z" => Link M.val×Fin 3

def rawTopNativeA0PhysicalEndpoint432(step:ActualOrdinaryHistoryStep)(x:Site N.val)(z:LiftVector):Site M.val:=
  actualA0OriginalNativeSiteOfCoord432 (fun k=>actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+
    (z k:ZMod M.val))

def rawTopNativeA0PhysicalRootLeaf432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (z:LiftVector)(p:Y)(q:Z):ℝ:=
  match p with
  | .inr _=>0
  | .inl (e,c)=>if rawTopNativeA0PhysicalEndpoint432 (M:=M) step e.1 z=q.1.1∧c=q.2 then
      actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step
        (actualA0OriginalNativeRegisteredResidue432 step e.1) e.2 q.1.2 z
    else 0

def rawTopNativeA0PhysicalRootMatrix432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep):
    Matrix Y Z ℝ:=
  fun p q=>∑'z,rawTopNativeA0PhysicalRootLeaf432 steps step z p q

theorem rawTopNativeA0PhysicalRootLeafRead432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (B:RawTopPhysicalPotential432 M.val)(p:Y)(z:LiftVector):
    (∑q:Z,rawTopNativeA0PhysicalRootLeaf432 steps step z p q*B q.1 q.2)=
    match p with
    | .inr _=>0
    | .inl (e,c)=>∑j:Fin 4,
        actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step
          (actualA0OriginalNativeRegisteredResidue432 step e.1) e.2 j z*
          B (rawTopNativeA0PhysicalEndpoint432 (M:=M) step e.1 z,j) c:=by
  classical
  cases p with
  | inr y=>simp [rawTopNativeA0PhysicalRootLeaf432]
  | inl p=>
    rcases p with ⟨e,c⟩
    change (∑q:(Site M.val×Fin 4)×Fin 3,_)=_
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [rawTopNativeA0PhysicalRootLeaf432]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (rawTopNativeA0PhysicalEndpoint432 (M:=M) step e.1 z)]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc';simp [Ne.symm hc']
      · simp
    · intro x _ hx;simp [Ne.symm hx]
    · simp

theorem rawTopNativeA0PhysicalRootLeafAbsolute432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hAbs:∀r:HistAlias step.L,∀i j:Fin 4,Summable (fun z:LiftVector=>
      |actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step r i j z|))
    (p:Y)(q:Z):Summable (fun z=>|rawTopNativeA0PhysicalRootLeaf432 steps step z p q|):=by
  classical
  cases p with
  | inr y=>simp [rawTopNativeA0PhysicalRootLeaf432]
  | inl p=>
    rcases p with ⟨e,c⟩
    apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ (hAbs (actualA0OriginalNativeRegisteredResidue432 step e.1) e.2 q.1.2)
    intro z
    change |(if rawTopNativeA0PhysicalEndpoint432 (M:=M) step e.1 z=q.1.1∧c=q.2 then
      actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step
        (actualA0OriginalNativeRegisteredResidue432 step e.1) e.2 q.1.2 z else 0)|≤_
    split
    · exact le_refl _
    · simpa only [abs_zero] using abs_nonneg (actualA0LiteralCenteredPhysicalCoeff432
        (actualOldDiagonalHistory432 steps) step (actualA0OriginalNativeRegisteredResidue432 step e.1) e.2 q.1.2 z)


theorem rawTopNativeA0PhysicalEndpointDistance432(step:ActualOrdinaryHistoryStep)
    (x:Site N.val)(z:LiftVector):
    dist (nativeCenteredParent (m:=M.val) step.L x)
      (toNativeSite (rawTopNativeA0PhysicalEndpoint432 (M:=M) step x z))≤
      (actualOrdinaryEllCoverLength432 z:ℝ):=by
  let y:=actualA0OriginalNativeSiteOfCoord432 (actualA0OriginalNativeRegisteredParent432 (M:=M) step x)
  have hy:toNativeSite y=nativeCenteredParent (m:=M.val) step.L x:=by
    change toNativeSite (rawTopOriginalJointParent432 N M step x)=_
    rw [rawTopNativeJointParentEq432]
    exact actualOldNativePhysicalParentToNative432 step.L x
  have he:rawTopNativeA0PhysicalEndpoint432 (M:=M) step x z=endSigned y (canonicalRoute z):=by
    apply (Function.LeftInverse.injective (f:=actualA0OriginalNativeSiteCoord432)
      actualA0OriginalNativeSiteCoordInv432)
    funext k
    unfold rawTopNativeA0PhysicalEndpoint432 y
    rw [actualA0OriginalNativeCoordSite432,actualA0OriginalNativeSignedEndCoord432,canonicalRoute_net,
      actualA0OriginalNativeCoordSite432]
  have hOne(t:Site M.val):nativeCenteredParent (m:=M.val) 1 t=toNativeSite t:=by
    funext k
    unfold nativeCenteredParent toNativeSite
    simp
  rw [←hy,he,←hOne y,←hOne (endSigned y (canonicalRoute z))]
  exact (actualOldNativeParentPathDist432 1 (m:=M.val) (by omega) _ _).trans
    (by rw [canonicalRoute_length];rfl)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0PhysicalRootLeafRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0PhysicalRootLeafAbsolute432
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0PhysicalEndpointDistance432
