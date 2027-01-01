import ActualOccupiedAugmentedReferenceLaw432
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
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualRepairInstructionOrbit851
open MeasureTheory
open scoped BigOperators ENNReal

section IntegralCap
variable {Out:Type*}[Fintype Out][LinearOrder Out]
variable {Z:Type*}[MeasurableSpace Z](μ:Measure Z)[IsProbabilityMeasure μ]

/-- Coefficientwise integral of one full finite output vector does
not incur the number of exterior target subsets. Triangle is taken
before the ONE shared physical expectation. -/
theorem actualCoefficientIntegral_l1_cap (V:Z→ExteriorAlgebra ℂ (Out→₀ℂ))
    (B:ℝ)(hB:0≤B)
    (hInt:∀o:Finset Out,Integrable (fun z=>actualOutputCoefficient o (V z)) μ)
    (hBound:∀z,actualExteriorL1 (V z)≤B):
    actualExteriorL1 (actualCoefficientIntegral μ V)≤B:=by
  classical
  unfold actualExteriorL1
  simp_rw [actualCoefficientIntegral_read]
  calc
    _≤∑o:Finset Out,∫z,‖actualOutputCoefficient o (V z)‖ ∂μ:=
      Finset.sum_le_sum (fun _ _=>norm_integral_le_integral_norm _)
    _=∫z,actualExteriorL1 (V z) ∂μ:=by
      unfold actualExteriorL1
      symm
      apply integral_finset_sum
      intro o _
      exact (hInt o).norm
    _≤∫_:Z,B ∂μ:=by
      apply integral_mono_ae
      · unfold actualExteriorL1
        exact integrable_finset_sum _ (fun o _=>(hInt o).norm)
      · exact integrable_const _
      · exact ae_of_all _ hBound
    _=B:=by simp

end IntegralCap

variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable {Seed K Optional:Type*}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (S:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
variable (read:ActualSelectedGasKey S→Finset (ActualOccupiedReferenceKey N M))
variable (TagValue:ActualReferenceTag M→Type*)[∀t,MeasurableSpace (TagValue t)]
variable (tagLaw:∀t,Measure (TagValue t))[∀t,IsProbabilityMeasure (tagLaw t)]
local notation "Comp" => ActualPhysicalComponent N M L cutN S D

variable {nf nc:ℕ}[NeZero nf][NeZero nc]
local instance : NeZero (384*nf):=⟨by have h:=NeZero.ne nf;omega⟩
local instance : NeZero (384*nc):=⟨by have h:=NeZero.ne nc;omega⟩
variable (Rf Rc:ℕ){Gf Gc:Type}
 [Fintype Gf][Nonempty Gf][DecidableEq Gf][Fintype Gc][Nonempty Gc][DecidableEq Gc]
variable (hnf:2*Rf<nf)(hnc:2*Rc<nc)
variable (af:∀v:ActualInstructionCycleKey (n:=nf) Rf,ActualCycleAllocation
    (cyclePeriod (n:=nf) v.1.val.val-1) Comp)
variable (ac:∀v:ActualInstructionCycleKey (n:=nc) Rc,ActualCycleAllocation
    (cyclePeriod (n:=nc) v.1.val.val-1) Comp)
variable (mf:Site (384*nf)→Option Comp)(mc:Site (384*nc)→Option Comp)

abbrev PhysicalRef (c:Comp):=
  ActualLocalOccupiedReference N M L cutN S D read TagValue c
abbrev PhysicalInstruction (c:Comp):=
  ActualDoubleLocalInstruction Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c

/-- Exact actual full local vector after conditional Gaussian,
occupied reference Haar and original finite repair instruction
law. Each instruction argument is a joint retained piece tuple.
No independent per-site instruction weights and no second
coefficientwise normalization. -/
def actualLocalReferenceInstructionVector
    (c:Comp)(F:PhysicalRef N M L cutN S D read TagValue c→
      PhysicalInstruction N M L cutN S D Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c→GraphExt (Slot M)):
    GraphExt (Slot M):=
  ∑a:PhysicalInstruction N M L cutN S D Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c,
    actualDoubleLocalInstructionWeight Rf Rc hnf hnc af ac mf mc c a •
      actualCoefficientIntegral (actualLocalOccupiedReferenceMeasure N M L cutN S D read TagValue tagLaw c)
        (fun r=>F r a)

/-- Feed the actual chronological complete selected vector at each
held physical reference/instruction tuple directly into its own
actual selected covariance precision Q; β is the same coupling.
The supplied V is intended to be the literal
actualChronologicalSelectedVector of that chart, not an independently
specified normalized theory. -/
def actualLocalReferenceInstructionGaussianVector {ι:Type*}[Fintype ι][DecidableEq ι]
    (c:Comp)(β:ℂ)
    (Q:PhysicalRef N M L cutN S D read TagValue c→
       PhysicalInstruction N M L cutN S D Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c→Matrix ι ι ℝ)
    (V:PhysicalRef N M L cutN S D read TagValue c→
       PhysicalInstruction N M L cutN S D Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c→
       (ι→ℝ)→GraphExt (Slot M)):GraphExt (Slot M):=
  actualLocalReferenceInstructionVector N M L cutN S D read TagValue tagLaw Rf Rc hnf hnc af ac mf mc
    c (fun r a=>actualChronologicalGaussianVector (Q r a) β (V r a))

theorem actualLocalReferenceInstructionVector_cap
    (c:Comp)(F:PhysicalRef N M L cutN S D read TagValue c→
      PhysicalInstruction N M L cutN S D Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c→GraphExt (Slot M))
    (B:ℝ)(hB:0≤B)
    (hInt:∀a o,Integrable (fun r=>actualOutputCoefficient o (F r a))
      (actualLocalOccupiedReferenceMeasure N M L cutN S D read TagValue tagLaw c))
    (hBound:∀r a,actualExteriorL1 (F r a)≤B):
    actualExteriorL1 (actualLocalReferenceInstructionVector N M L cutN S D read TagValue tagLaw Rf Rc hnf hnc af ac mf mc c F)≤B:=by
  classical
  unfold actualLocalReferenceInstructionVector
  refine (Step17Source.Occupied.HardTwo.actualExteriorL1_sum' _).trans ?_
  simp only [Step17Source.Occupied.HardTwo.actualExteriorL1_smul']
  calc
    _≤∑a:PhysicalInstruction N M L cutN S D Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c,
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
theorem actualReferenceInstructionProductReassembly
    (f:∀c:Comp,PhysicalRef N M L cutN S D read TagValue c→
      PhysicalInstruction N M L cutN S D Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c→ℂ):
    let rf:=actualAllocatedInstructionFieldReceipts Rf hnf af mf (G:=Gf)
    let rc:=actualAllocatedInstructionFieldReceipts Rc hnc ac mc (G:=Gc)
    (∫r:∀k:UsedOccupiedRef N M S read,actualOccupiedReferenceValue N M TagValue k.1,
       ∑a:DisplacementFields (n:=nf) Rf×ScaledMarks nf Gf,
       ∑b:DisplacementFields (n:=nc) Rc×ScaledMarks nc Gc,
       (instructionLaw Rf a:ℂ)*(instructionLaw Rc b:ℂ)*
       ∏c:Comp,f c (fun k=>r k.1)
         (fun p=>(rf p).read (actualInstructionPieceEquiv Rf a p) c,
          fun p=>(rc p).read (actualInstructionPieceEquiv Rc b p) c)
      ∂Measure.pi (fun k=>actualOccupiedReferenceMeasure N M TagValue tagLaw k.1))=
    ∏c:Comp,∫r,
       ∑a:PhysicalInstruction N M L cutN S D Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c,
        actualDoubleLocalInstructionWeight Rf Rc hnf hnc af ac mf mc c a*f c r a
      ∂actualLocalOccupiedReferenceMeasure N M L cutN S D read TagValue tagLaw c:=by
  classical
  intro rf rc
  -- Reindex at each fixed global reference draw; then use the
  -- true augmented reference fiber product. No Fubini shortcut
  -- with an independently sampled repair field.
  calc
    _=∫r:∀k:UsedOccupiedRef N M S read,actualOccupiedReferenceValue N M TagValue k.1,
      ∏c:Comp,∑a:PhysicalInstruction N M L cutN S D Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c,
        actualDoubleLocalInstructionWeight Rf Rc hnf hnc af ac mf mc c a*f c (fun k=>r k.1) a
      ∂Measure.pi (fun k=>actualOccupiedReferenceMeasure N M TagValue tagLaw k.1):=by
          apply integral_congr_ae
          filter_upwards [] with r
          exact actualDoubleInstructionGroupedExpectation Rf Rc hnf hnc af ac mf mc (fun c a=>f c (fun k=>r k.1) a)
    _=_:=actualAugmentedReferenceFiberIntegral N M L cutN S D read TagValue tagLaw
      (fun c r=>∑a:PhysicalInstruction N M L cutN S D Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c,
        actualDoubleLocalInstructionWeight Rf Rc hnf hnc af ac mf mc c a*f c r a)

end Step17Source.Occupied.Marked
