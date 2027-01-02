import ActualFirstRawAugmentedReferenceLaw432
import ActualChronologicalReferenceInstructionVector432
import ActualFirstRawPhysicalOuterRead432
import ActualOccupiedDoubleInstructionIntegration432
import ActualChronologicalConnectedFullBank432

/-! Actual outer selected physical reference/repair law, AFTER the
same conditional used Gaussian coefficient source. Add both true
independent reference-lattice instruction fields, each with its
actual cyclic-group marginal. Haar includes pure gauge references
and occupied repair site frames. All-output cap survives the actual
probability outer integration, with no new local denominator.
Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualRepairInstructionOrbit851
open MeasureTheory
open scoped BigOperators ENNReal

variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable {Seed K Optional:Type*}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (S:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
variable (read:ActualSelectedGasKey S→Finset (ActualFirstRawOccupiedReferenceKey432 N M))
variable (TagValue:ActualReferenceTag M→Type*)[∀t,MeasurableSpace (TagValue t)]
variable (tagLaw:∀t,Measure (TagValue t))[∀t,IsProbabilityMeasure (tagLaw t)]
local notation "Comp" => ActualPhysicalComponent N M L cutN S D

local notation "nf" => (N*2).val
local notation "nc" => M.val
local instance : NeZero nf:=⟨(N*2).ne_zero⟩
local instance : NeZero nc:=⟨M.ne_zero⟩
local instance : NeZero (384*nf):=⟨by have h:=NeZero.ne nf;omega⟩
local instance : NeZero (384*nc):=⟨by have h:=NeZero.ne nc;omega⟩
variable (rF rC:ℕ)
local notation "Rf" => 384*rF
local notation "Rc" => 384*rC
variable{Gf Gc:Type}
 [Fintype Gf][Nonempty Gf][DecidableEq Gf][Fintype Gc][Nonempty Gc][DecidableEq Gc]
variable (hnf:2*Rf<nf)(hnc:2*Rc<nc)
variable (af:∀v:ActualInstructionCycleKey (n:=nf) Rf,ActualCycleAllocation
    (cyclePeriod (n:=nf) v.1.val.val-1) Comp)
variable (ac:∀v:ActualInstructionCycleKey (n:=nc) Rc,ActualCycleAllocation
    (cyclePeriod (n:=nc) v.1.val.val-1) Comp)
variable (mf:Site (384*nf)→Option Comp)(mc:Site (384*nc)→Option Comp)

abbrev FirstRawPhysicalRef432 (c:Comp):=
  ActualFirstRawLocalOccupiedReference432 N M L cutN S D read TagValue c
abbrev FirstRawPhysicalInstruction432 (c:Comp):=
  ActualDoubleLocalInstruction Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c

/-- Exact actual full local vector after conditional Gaussian,
occupied reference Haar and original finite repair instruction
law. Each instruction argument is a joint retained piece tuple.
No independent per-site instruction weights and no second
coefficientwise normalization. -/
def actualFirstRawLocalReferenceInstructionVector432
    (c:Comp)(F:FirstRawPhysicalRef432 N M L cutN S D read TagValue c→
      FirstRawPhysicalInstruction432 N M L cutN S D rF rC hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c→GraphExt (Slot M)):
    GraphExt (Slot M):=
  ∑a:FirstRawPhysicalInstruction432 N M L cutN S D rF rC hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c,
    actualDoubleLocalInstructionWeight Rf Rc hnf hnc af ac mf mc c a •
      actualCoefficientIntegral (actualFirstRawLocalOccupiedReferenceMeasure432 N M L cutN S D read TagValue tagLaw c)
        (fun r=>F r a)

/-- Feed the actual chronological complete selected vector at each
held physical reference/instruction tuple directly into its own
actual selected covariance precision Q; β is the same coupling.
The supplied V is intended to be the literal
actualChronologicalSelectedVector of that chart, not an independently
specified normalized theory. -/
def actualFirstRawLocalReferenceInstructionGaussianVector432 {ι:Type*}[Fintype ι][DecidableEq ι]
    (c:Comp)(β:ℂ)
    (Q:FirstRawPhysicalRef432 N M L cutN S D read TagValue c→
       FirstRawPhysicalInstruction432 N M L cutN S D rF rC hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c→Matrix ι ι ℝ)
    (V:FirstRawPhysicalRef432 N M L cutN S D read TagValue c→
       FirstRawPhysicalInstruction432 N M L cutN S D rF rC hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c→
       (ι→ℝ)→GraphExt (Slot M)):GraphExt (Slot M):=
  actualFirstRawLocalReferenceInstructionVector432 N M L cutN S D read TagValue tagLaw rF rC hnf hnc af ac mf mc
    c (fun r a=>actualChronologicalGaussianVector (Q r a) β (V r a))

theorem actualFirstRawLocalReferenceInstructionVectorCap432
    (c:Comp)(F:FirstRawPhysicalRef432 N M L cutN S D read TagValue c→
      FirstRawPhysicalInstruction432 N M L cutN S D rF rC hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c→GraphExt (Slot M))
    (B:ℝ)(hB:0≤B)
    (hInt:∀a o,Integrable (fun r=>actualOutputCoefficient o (F r a))
      (actualFirstRawLocalOccupiedReferenceMeasure432 N M L cutN S D read TagValue tagLaw c))
    (hBound:∀r a,actualExteriorL1 (F r a)≤B):
    actualExteriorL1 (actualFirstRawLocalReferenceInstructionVector432 N M L cutN S D read TagValue tagLaw rF rC hnf hnc af ac mf mc c F)≤B:=by
  classical
  unfold actualFirstRawLocalReferenceInstructionVector432
  refine (Step17Source.Occupied.HardTwo.actualExteriorL1_sum' _).trans ?_
  simp only [Step17Source.Occupied.HardTwo.actualExteriorL1_smul']
  calc
    _≤∑a:FirstRawPhysicalInstruction432 N M L cutN S D rF rC hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c,
      ‖actualDoubleLocalInstructionWeight Rf Rc hnf hnc af ac mf mc c a‖*B:=by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact actualCoefficientIntegral_l1_cap _ _ B hB (hInt a) (fun r=>hBound r a)
    _=B:=by rw [←Finset.sum_mul,actualDoubleLocalInstructionNormMass,one_mul]

/-- Exact product reassembly of actual scalar coefficient functions
from physical joined components. Integrate conditional Gaussian
coefficient inside f first; then actual independent FINE/COARSE
correlated instruction fields and occupied augmented Haar references.
This scalar identity applies coefficientwise to complete even
exterior products after their finite actual canonical multiplication. -/
theorem actualFirstRawReferenceInstructionProductReassembly432
    (f:∀c:Comp,FirstRawPhysicalRef432 N M L cutN S D read TagValue c→
      FirstRawPhysicalInstruction432 N M L cutN S D rF rC hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c→ℂ):
    let rf:=actualAllocatedInstructionFieldReceipts Rf hnf af mf (G:=Gf)
    let rc:=actualAllocatedInstructionFieldReceipts Rc hnc ac mc (G:=Gc)
    (∫r:∀k:FirstRawUsedOccupiedRef432 N M S read,actualFirstRawOccupiedReferenceValue432 N M TagValue k.1,
       ∑a:DisplacementFields (n:=nf) Rf×ScaledMarks nf Gf,
       ∑b:DisplacementFields (n:=nc) Rc×ScaledMarks nc Gc,
       (instructionLaw Rf a:ℂ)*(instructionLaw Rc b:ℂ)*
       ∏c:Comp,f c (fun k=>r k.1)
         (fun p=>(rf p).read (actualInstructionPieceEquiv Rf a p) c,
          fun p=>(rc p).read (actualInstructionPieceEquiv Rc b p) c)
      ∂Measure.pi (fun k=>actualFirstRawOccupiedReferenceMeasure432 N M TagValue tagLaw k.1))=
    ∏c:Comp,∫r,
       ∑a:FirstRawPhysicalInstruction432 N M L cutN S D rF rC hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c,
        actualDoubleLocalInstructionWeight Rf Rc hnf hnc af ac mf mc c a*f c r a
      ∂actualFirstRawLocalOccupiedReferenceMeasure432 N M L cutN S D read TagValue tagLaw c:=by
  classical
  intro rf rc
  -- Reindex at each fixed global reference draw; then use the
  -- true augmented reference fiber product. No Fubini shortcut
  -- with an independently sampled repair field.
  calc
    _=∫r:∀k:FirstRawUsedOccupiedRef432 N M S read,actualFirstRawOccupiedReferenceValue432 N M TagValue k.1,
      ∏c:Comp,∑a:FirstRawPhysicalInstruction432 N M L cutN S D rF rC hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c,
        actualDoubleLocalInstructionWeight Rf Rc hnf hnc af ac mf mc c a*f c (fun k=>r k.1) a
      ∂Measure.pi (fun k=>actualFirstRawOccupiedReferenceMeasure432 N M TagValue tagLaw k.1):=by
          apply integral_congr_ae
          filter_upwards [] with r
          exact actualDoubleInstructionGroupedExpectation Rf Rc hnf hnc af ac mf mc (fun c a=>f c (fun k=>r k.1) a)
    _=_:=actualFirstRawAugmentedReferenceFiberIntegral432 N M L cutN S D read TagValue tagLaw
      (fun c r=>∑a:FirstRawPhysicalInstruction432 N M L cutN S D rF rC hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c,
        actualDoubleLocalInstructionWeight Rf Rc hnf hnc af ac mf mc c a*f c r a)

end Step17Source.Occupied.Marked
