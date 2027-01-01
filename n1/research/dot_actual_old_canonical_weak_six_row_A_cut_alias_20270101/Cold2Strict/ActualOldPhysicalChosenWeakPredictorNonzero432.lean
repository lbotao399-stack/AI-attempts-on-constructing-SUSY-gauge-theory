import ActualOldPhysicalBorelSharedBank432
import ActualOldBorelSharedBondPredictorNonzero432

/-! Actual selected DQ with the same Borel compact-minimizing shared
site table. Its nonzero predictor is received from original true
weak physical read witnesses; the existence of comparison gauges
is pointwise, not a measurable selection problem. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
attribute [local instance] Classical.propDecidable
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T0:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "D" => fun U b=>actualFirstSharedSiteBondRecord432 N M L J
  (actualOldPhysicalBorelSharedTable432 N M L J T0 hL hNM U) hL hNM b
local notation "root" => fun y=>fineCenter L hL hNM y
local notation "W" => fun y=>actualOrderedFrameTable ((root) y) T0.lift (T0.order y)

/-- True selected weak physical witnesses of the actual two endpoint
pair banks and the complete common connector path bank. Geometry is
the same original T, never an independently fitted predictor. -/
structure ActualOldChosenSharedWeakBond432(U:Config N.val)(b:Link M.val) where
  gL:Site N.val→SU2
  gR:Site N.val→SU2
  gB:Site N.val→SU2
  ε:ℝ
  εU:ℝ
  hε:0≤ε
  hWL:∀i j o,chord (actualOldOrderedCompactBasedPair432 (actualOldJetGaugeField432 gL U)
    ((W) b.1) i j o)≤ε
  hWR:∀i j o,chord (actualOldOrderedCompactBasedPair432 (actualOldJetGaugeField432 gR U)
    ((W) (advance b.1 b.2)) i j o)≤ε
  hRead:∀d:ActualFirstVariableOffsetChoice L J,
    ∀e∈routeStoredLinks ((D) U b).rootL (actualOrderedLiftRoute ((D) U b).σL (((D) U b).lift (((D) U b).member d))) ++
      routeStoredLinks (endSigned ((D) U b).rootL (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl ((D) U b).axis)) ++
      routeStoredLinks (endSigned ((D) U b).rootR (actualOrderedLiftRoute ((D) U b).σR (((D) U b).lift (((D) U b).member d))))
        (reverseGaugeRoute (actualOrderedLiftRoute ((D) U b).σR (((D) U b).lift (((D) U b).member d)))),
      chord (actualOldJetGaugeField432 gB U e)≤εU
  hDelay:∀d:ActualFirstVariableOffsetChoice L J,4*(Real.sqrt 3*actualOldCompactWeakLogBound432 I ε)+
    (((actualOrderedLiftRoute ((D) U b).σL (((D) U b).lift (((D) U b).member d))).length:ℝ)+L+
      (reverseGaugeRoute (actualOrderedLiftRoute ((D) U b).σR (((D) U b).lift (((D) U b).member d)))).length)*εU<1

theorem actualOldPhysicalChosenSharedWeakPredictorNonzero432(U:Config N.val)(b:Link M.val)
    (R:ActualOldChosenSharedWeakBond432 N M L J T0 hL hNM U b):
    actualOldDirectReferencePredictorMatrix432 N U ((D) U b)≠0:=by
  let B:=actualOldCompactWeakLogBound432 I R.ε
  have hB:0≤B:=by have he:=R.hε; unfold B actualOldCompactWeakLogBound432; positivity
  have hLz:=actualOldPhysicalBorelSharedWeakCap432 N M L J T0 hL hNM U b.1 R.gL R.ε R.hε R.hWL
  have hRz:=actualOldPhysicalBorelSharedWeakCap432 N M L J T0 hL hNM U (advance b.1 b.2) R.gR R.ε R.hε R.hWR
  exact actualOldBorelSharedBondPredictorNonzero432 N hL R.gB U ((D) U b)
    (R.gL ((root) b.1)) (R.gR ((root) (advance b.1 b.2))) B R.εU hB
    (fun p=>hLz p.1 p.2) (fun p=>hRz p.1 p.2) R.hRead R.hDelay

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalChosenSharedWeakPredictorNonzero432
