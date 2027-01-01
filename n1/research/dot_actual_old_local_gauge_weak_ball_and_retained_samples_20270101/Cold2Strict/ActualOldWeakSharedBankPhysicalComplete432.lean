import ActualOldWeakSharedWitnessBank432
import ActualOldCompactBasedPairWeakReads432
import ActualOldWeakSharedBankSiteTable432
import ActualOldFrameGaugeLogChordCap432
import ActualOldProtectedPredictorNonzeroFromWeakReads432
import ActualOldOrderedCompactMinRootChord432
import ActualFramePairChordSquare432
import ActualOldFramePairMatrixGauge432
import ActualOldCompactFrameCostGauge432

/-! Exact original shared weak selected physical read, predictor, compact-minimum and mean-zero completion; one native module for reduced import cost. -/

/-! Literal original shared protected site table population on
actual selected local weak sites, same common geometry and
sample labels. Outside the genuine selected site roster the
original table entries remain unchanged. No global weak field
or independent stationary fit. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
set_option maxHeartbeats 400000
set_option profiler true
set_option maxRecDepth 6000
noncomputable section
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T0:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
variable (U:Config N.val)(S:Finset (Site M.val))(g:Site M.val→Site N.val→SU2)
variable (ε:ℝ)(hε:0≤ε)(hsmall:actualOldCompactWeakLogBound432 I ε<Real.pi)
local notation "root" y=>fineCenter L hL hNM y
local notation "W" y=>actualOrderedFrameTable (root y) T0.lift (T0.order y)
local notation "Ug" y=>actualOldJetGaugeField432 (g y) U


/-- Native actual hW producer: one common local gauge per site,
all true pair path reads and genuine route lengths. -/
def actualOldWeakSharedWitnessBankFromReads432 (η:ℝ)
    (hRead:∀y∈S,∀i j o,
      ∀e∈routeStoredLinks (root y) (actualOrderedLiftRoute (T0.order y) (T0.lift i)) ++
        routeStoredLinks (endSigned (root y) (canonicalRoute (T0.lift i)))
          (actualOrderedLiftRoute o (T0.lift j-T0.lift i)) ++
        routeStoredLinks (endSigned (root y) (actualOrderedLiftRoute (T0.order y) (T0.lift j)))
          (reverseGaugeRoute (actualOrderedLiftRoute (T0.order y) (T0.lift j))),
          chord ((Ug y) e)≤η)
    (hLen:∀y∈S,∀i j o,
      (((actualOrderedLiftRoute (T0.order y) (T0.lift i)).length:ℝ)+
        (actualOrderedLiftRoute o (T0.lift j-T0.lift i)).length+
        (reverseGaugeRoute (actualOrderedLiftRoute (T0.order y) (T0.lift j))).length)*η≤ε):
    ActualOldWeakSharedWitnessBank432 N M L J T0 hL hNM U S g ε:=
  actualOldWeakSharedWitnessBank432 N M L J T0 hL hNM U S g ε hε hsmall
    (fun y hy i j o=>(actualOldCompactBasedPairWeakReads432 (Ug y) (root y) T0.lift
      (T0.order y) i j o η (hRead y hy i j o)).trans (hLen y hy i j o))
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldWeakSharedWitnessBankFromReads432


/-! Literal original shared protected site table population on
actual selected local weak sites, same common geometry and
sample labels. Outside the genuine selected site roster the
original table entries remain unchanged. No global weak field
or independent stationary fit. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
set_option maxHeartbeats 400000
set_option profiler true
set_option maxRecDepth 6000
noncomputable section
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T0:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
variable (U:Config N.val)(S:Finset (Site M.val))(g:Site M.val→Site N.val→SU2)
variable (ε:ℝ)
local notation "root" y=>fineCenter L hL hNM y
local notation "W" y=>actualOrderedFrameTable (root y) T0.lift (T0.order y)
local notation "Ug" y=>actualOldJetGaugeField432 (g y) U


variable (B:ActualOldWeakSharedWitnessBank432 N M L J T0 hL hNM U S g ε)

local notation "T" => actualOldWeakSharedBankSiteTable432 N M L J T0 hL hNM U S g ε B


theorem actualOldWeakSharedBankAnyGaugeChord432(y:Site M.val)(hy:y∈S)
    (v:SU2)(hε:0≤ε)(x:I):
    chord (actualFrameExpGroup (fun c=>actualOldFrameLogGauge432 v ((T).z y) (x,c)))≤
      Real.sqrt 3*actualOldCompactWeakLogBound432 I ε:=by
  change chord (actualFrameExpGroup (fun c=>actualOldFrameLogGauge432 v
    (actualOldWeakSharedBankSiteZ432 N M L J T0 hL hNM U S g ε B y) (x,c)))≤_
  rw [actualOldWeakSharedBankSiteZ432,dif_pos hy]
  apply actualOldFrameGaugeLogChordCap432
  · unfold actualOldCompactWeakLogBound432
    positivity
  · exact (B.witness y hy).bound

local notation "D" b => actualFirstSharedSiteBondRecord432 N M L J T hL hNM b
local notation "Bz" => Real.sqrt 3*actualOldCompactWeakLogBound432 I ε

theorem actualOldWeakSharedBankPredictorNonzero432(b:Link M.val)
    (hε:0≤ε)(hy:b.1∈S)(hyr:advance b.1 b.2∈S)
    (gb:Site N.val→SU2)(εU:ℝ)
    (hread:∀d:ActualFirstVariableOffsetChoice L J,
      ∀e∈routeStoredLinks (D b).rootL (actualOrderedLiftRoute (D b).σL ((D b).lift ((D b).member d))) ++
        routeStoredLinks (endSigned (D b).rootL (canonicalRoute (actualFirstVariableOffset L J d)))
          (List.replicate L (.inl (D b).axis)) ++
        routeStoredLinks (endSigned (D b).rootR (actualOrderedLiftRoute (D b).σR ((D b).lift ((D b).member d))))
          (reverseGaugeRoute (actualOrderedLiftRoute (D b).σR ((D b).lift ((D b).member d)))),
        chord (actualOldJetGaugeField432 gb U e)≤εU)
    (hdelay:∀d:ActualFirstVariableOffsetChoice L J,4*Bz+
      (((actualOrderedLiftRoute (D b).σL ((D b).lift ((D b).member d))).length:ℝ)+L+
        (reverseGaugeRoute (actualOrderedLiftRoute (D b).σR ((D b).lift ((D b).member d)))).length)*εU<1):
    actualOldDirectReferencePredictorMatrix432 N U (D b)≠0:=by
  apply actualOldProtectedPredictorNonzeroFromWeakReads432 N hL gb U (D b) Bz εU
  · intro x
    exact actualOldWeakSharedBankAnyGaugeChord432 N M L J T0 hL hNM U S g ε B b.1 hy
      (gb ((D b).rootL)) hε x
  · intro x
    exact actualOldWeakSharedBankAnyGaugeChord432 N M L J T0 hL hNM U S g ε B (advance b.1 b.2) hyr
      (gb ((D b).rootR)) hε x
  · exact hread
  · exact hdelay
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldWeakSharedBankPredictorNonzero432


/-! True complete physical based compact pair bank transforms by
one root gauge. Thus the genuine weak compact minimizer returns
to original physical compact minimum, not only a stationary fit. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameRowMinimizer851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathJetPrice851
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldCompactBasedPairMatrix432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(i j:I)(o:FrameOrder):
    fundamental (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)=
      actualFramePairMatrix U (actualOrderedFrameTable r lift σ) 0 i j o:=by
  unfold actualOldOrderedCompactBasedPair432 actualFramePairMatrix
  simp only [fund_mul,actualFramePathGroupRead432]

theorem actualOldOrderedCompactBasedGauge432(g:Site n→SU2)(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(i j:I)(o:FrameOrder):
    actualOldOrderedCompactBasedPair432 (actualOldJetGaugeField432 g U) (actualOrderedFrameTable r lift σ) i j o=
      g r*actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o*(g r)⁻¹:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental _=fundamental _
  rw [fund_mul,fund_mul,actualOldCompactBasedPairMatrix432,actualOldCompactBasedPairMatrix432]
  have hz:actualOldFrameInputGauge432 g (0:ActualFrameInput n)=0:=by
    funext p
    simp [actualOldFrameInputGauge432,actualOldRootColorRotate432]
  have hm:=actualOldOrderedFramePairMatrixGauge432 g U 0 r lift σ i j o
  rw [hz] at hm
  exact hm

theorem actualOldCompactExpGauge432(u:SU2)(v:Fin 3→ℝ):
    actualFrameExpGroup (actualOldRootColorRotate432 u v)=u*actualFrameExpGroup v*u⁻¹:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental _=fundamental _
  rw [fund_mul,fund_mul,actualFrameExpGroupMatrix,actualFrameExpGroupMatrix]
  exact actualOldFrameExpGauge432 u v
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrderedCompactBasedGauge432
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactExpGauge432


/-! Literal original shared protected site table population on
actual selected local weak sites, same common geometry and
sample labels. Outside the genuine selected site roster the
original table entries remain unchanged. No global weak field
or independent stationary fit. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameRowMinimizer851
open scoped BigOperators
set_option maxHeartbeats 400000
set_option profiler true
set_option maxRecDepth 6000
noncomputable section
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T0:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
variable (U:Config N.val)(S:Finset (Site M.val))(g:Site M.val→Site N.val→SU2)
variable (ε:ℝ)
local notation "root" y=>fineCenter L hL hNM y
local notation "W" y=>actualOrderedFrameTable (root y) T0.lift (T0.order y)
local notation "Ug" y=>actualOldJetGaugeField432 (g y) U


variable (B:ActualOldWeakSharedWitnessBank432 N M L J T0 hL hNM U S g ε)

local notation "T" => actualOldWeakSharedBankSiteTable432 N M L J T0 hL hNM U S g ε B


theorem actualOldWeakSharedBankMeanZero432(y:Site M.val)(hy:y∈S)(c:Fin 3):
    ∑i:I,(T).z y (i,c)=0:=by
  change (∑i:I,actualOldWeakSharedBankSiteZ432 N M L J T0 hL hNM U S g ε B y (i,c))=0
  rw [actualOldWeakSharedBankSiteZ432,dif_pos hy]
  unfold actualOldFrameLogGauge432 actualOldRootColorRotate432
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,(B.witness y hy).meanzero,mul_zero]
  simp

theorem actualOldWeakSharedBankCompactMinimum432(y:Site M.val)(hy:y∈S):
    ∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (W y)) (fun _=>1/24)
      (fun i=>actualFrameExpGroup (fun c=>(T).z y (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 U (W y)) (fun _=>1/24) q:=by
  let u:=g y (root y)
  let P:=actualOldOrderedCompactBasedPair432 U (W y)
  let Pg:=actualOldOrderedCompactBasedPair432 (Ug y) (W y)
  let hg:=fun i:I=>actualFrameExpGroup (fun c=>(B.witness y hy).z (i,c))
  have hP:actualOldPairGauge432 (fun _:I=>u⁻¹) Pg=P:=by
    funext i j o
    unfold actualOldPairGauge432 Pg P u
    rw [actualOldOrderedCompactBasedGauge432] <;> group
  have hback:actualOldFrameGauge432 (fun _:I=>u⁻¹) u⁻¹ hg=
      (fun i=>actualFrameExpGroup (fun c=>(T).z y (i,c))) :=by
    funext i
    change u⁻¹*hg i*(u⁻¹)⁻¹=actualFrameExpGroup
      (fun c=>actualOldWeakSharedBankSiteZ432 N M L J T0 hL hNM U S g ε B y (i,c))
    rw [actualOldWeakSharedBankSiteZ432,dif_pos hy]
    change u⁻¹*actualFrameExpGroup (fun c=>(B.witness y hy).z (i,c))*(u⁻¹)⁻¹=
      actualFrameExpGroup (actualOldRootColorRotate432 u⁻¹ (fun c=>(B.witness y hy).z (i,c)))
    exact (actualOldCompactExpGauge432 u⁻¹ (fun c=>(B.witness y hy).z (i,c))).symm
  have hm:=actualOldTotalCostGaugeMinimum432 (fun _:I=>u⁻¹) u⁻¹ Pg (fun _=>1/24) hg
    (B.witness y hy).minimum
  rw [hP,hback] at hm
  exact hm
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldWeakSharedBankCompactMinimum432
