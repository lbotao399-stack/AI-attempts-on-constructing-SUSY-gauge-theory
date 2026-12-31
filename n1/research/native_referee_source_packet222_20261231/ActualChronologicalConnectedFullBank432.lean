import ActualChronologicalFullSelectedIntegrated432
import ActualLemma11ComplexConnectedFlaggedRestore432
import ActualEvaluatedMarkedExteriorBank432

/-! Same-law integrated actual complete coefficient bank -> regular
ordered connected log and flagged restoration. Keep the number of
literal MARKED INPUT OCCURRENCES (not external label cardinal).
A multi-label prior coefficient still counts once. Output scalar
emission is the original Taylor/extraction decision, not merely
an empty Wick output. No new law or denominator. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFlaggedCorrectionOwner851 XuGap.ActualExteriorCoefficientRead851
open MeasureTheory
open scoped BigOperators
variable {Site Label ExtLabel Out:Type*}
 [DecidableEq Site][Fintype Label][DecidableEq Label]
 [LinearOrder ExtLabel][Fintype ExtLabel][LinearOrder Out][Fintype Out]

abbrev CoeffExt:=ExteriorAlgebra ℂ (Out→₀ℂ)
abbrev ExternalBank:=Finset ExtLabel→CoeffExt (Out:=Out)

/-- Integral of all actual canonical coordinates against SAME
reference measure. This is finite coefficientwise assembly; no
independent per-coordinate probability. -/
def actualCoefficientIntegral {Z:Type*}[MeasurableSpace Z]
    (μ:Measure Z)(V:Z→CoeffExt (Out:=Out)):CoeffExt (Out:=Out):=
  ∑o:Finset Out,(∫z,actualOutputCoefficient o (V z) ∂μ) • actualOutputBasis o

theorem actualCoefficientIntegral_read {Z:Type*}[MeasurableSpace Z]
    (μ:Measure Z)(V:Z→CoeffExt (Out:=Out))(o:Finset Out):
    actualOutputCoefficient o (actualCoefficientIntegral μ V)=
      ∫z,actualOutputCoefficient o (V z) ∂μ:=by
  classical
  unfold actualCoefficientIntegral actualOutputCoefficient
  simp

/-- Finite normalized complex Gaussian coefficient integration,
one actual joined source V. Further reference/instruction
integrations use their true local fiber law outside this same
coefficient. This is the direct actualChronologicalSelectedVector
instance, not a new local vacuum. -/
def actualChronologicalGaussianVector {ι:Type*}[Fintype ι][DecidableEq ι]
    (Q:Matrix ι ι ℝ)(β:ℂ)(V:(ι→ℝ)→CoeffExt (Out:=Out)):CoeffExt (Out:=Out):=
  actualCoefficientIntegral volume
    (fun z=>MagneticGrid.originalJoinedDensity944 Q β z • V z)

theorem actualChronologicalGaussianVector_read {ι:Type*}[Fintype ι][DecidableEq ι]
    (Q:Matrix ι ι ℝ)(β:ℂ)(V:(ι→ℝ)→CoeffExt (Out:=Out))(o:Finset Out):
    actualOutputCoefficient o (actualChronologicalGaussianVector Q β V)=
      ∫z,MagneticGrid.originalJoinedDensity944 Q β z*actualOutputCoefficient o (V z):=by
  rw [actualChronologicalGaussianVector,actualCoefficientIntegral_read]
  simp [map_smul,smul_eq_mul]

/-- Exact local completed physical activity: its true support D/X
and prior occurrence groups are from the literal selected graph;
value is the complete integrated vector of that component. Label
identity is the actual local record, not equality of these numbers. -/
structure ActualIntegratedFullActivity where
  X:Finset Site
  D:Finset Site
  markedInput:List (Finset ExtLabel)
  markedNonempty:∀I∈markedInput,I.Nonempty
  markedDisjoint:markedInput.Pairwise Disjoint
  value:CoeffExt (Out:=Out)

def ActualIntegratedFullActivity.labels (t:ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=ExtLabel)(Out:=Out)):
    Finset ExtLabel:=
  t.markedInput.foldr (·∪·) ∅

def ActualIntegratedFullActivity.bank (t:ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=ExtLabel)(Out:=Out)):
    ExternalBank (ExtLabel:=ExtLabel)(Out:=Out):=
  fun I=>if I=t.labels then t.value else 0

variable (Γ:Label→ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=ExtLabel)(Out:=Out))

/-- The scalar 0 here is ONLY a support projection to the existing
actual graph/tuple definitions; no coefficient is read from it. -/
def actualFullActivityShape (l:Label):ActualIntegratedGasRecord (Site:=Site):=
  ⟨(Γ l).X,(Γ l).D,0⟩

def actualFullBankUnit:ExternalBank (ExtLabel:=ExtLabel)(Out:=Out):=fun I=>if I=∅ then 1 else 0

def actualFullBankOrderedProd (odd:ExtLabel→Bool):
    List (ExternalBank (ExtLabel:=ExtLabel)(Out:=Out))→ExternalBank (ExtLabel:=ExtLabel)(Out:=Out)
  | []=>actualFullBankUnit
  | A::rest=>actualEvaluatedExternalProduct odd A (actualFullBankOrderedProd odd rest)

/-- Existing exact ordered regular cluster tuples and actual overlap
Ursell. A repeated regular label in different positions remains
a separate occurrence; external square-zero validity is checked by
the physical bank product. -/
abbrev ActualFullRegularTuple (H:ℕ):=
  ActualRegularOrderedTuple (actualFullActivityShape Γ) H

def actualFullRegularTupleBank (odd:ExtLabel→Bool){H:ℕ}(a:ActualFullRegularTuple Γ H):
    ExternalBank (ExtLabel:=ExtLabel)(Out:=Out):=
  if a.1.val=0 then fun _=>0 else
    fun I=>((actualRegularTupleUrsell (actualFullActivityShape Γ) a:ℂ)/
      (a.1.val.factorial:ℂ)) •
      actualFullBankOrderedProd odd
        (List.ofFn fun i:Fin a.1.val=>(Γ (a.2 i).1).bank) I

def actualFullRegularMarkCount {H:ℕ}(a:ActualFullRegularTuple Γ H):ℕ:=
  ∑i:Fin a.1.val,(Γ (a.2 i).1).markedInput.length

def actualFullRegularRootedSupport {H:ℕ}(a:ActualFullRegularTuple Γ H):Finset Site:=
  actualRegularTupleSupport (actualFullActivityShape Γ) a

/-- Selected flagged family has the actual output-flag support D.
Each connected regular tuple excluded by the selected flagged
UNION contributes its negative once. Its later multiplicity is
indexed by that same ordered tuple, not by every incident flag. -/
variable (F:Finset Label)
abbrev ActualSelectedFlaggedFull:=
  actualSelectedFlaggedRoster (actualFullActivityShape Γ) F

def actualFullOmittedRegular {H:ℕ}:Finset (ActualFullRegularTuple Γ H):=
  excludedLabels (fun f:ActualSelectedFlaggedFull Γ F=>(Γ f.1).X)
    (actualFullRegularRootedSupport Γ (H:=H))

def actualFullCorrectionCopy {H:ℕ}(odd:ExtLabel→Bool)
    (a:actualFullOmittedRegular Γ F (H:=H)):
    ExternalBank (ExtLabel:=ExtLabel)(Out:=Out):=
  fun I=>-(actualFullRegularTupleBank Γ odd a.1 I)

/-- Finite flagged correction term with actual multiplicities. The
outer m! is once per omitted connected log tuple, separate from
that tuple's n! and the first occupied E-copy factorial. -/
def actualFullRestoredPackingBank {H:ℕ}(odd:ExtLabel→Bool)
    (mult:actualFullOmittedRegular Γ F (H:=H)→ℕ):
    ExternalBank (ExtLabel:=ExtLabel)(Out:=Out):=by
  classical
  let flagged:=((actualSelectedFlaggedRoster (actualFullActivityShape Γ) F).toList.map
    (fun l=>(Γ l).bank))
  let corrections:=List.ofFn fun i:Fin (Fintype.card (actualFullOmittedRegular Γ F (H:=H)))=>
    let a:actualFullOmittedRegular Γ F (H:=H):=(Fintype.equivFin _).symm i
    List.replicate (mult a) (actualFullCorrectionCopy Γ F odd a)
  exact fun I=>(∏a:actualFullOmittedRegular Γ F (H:=H),( (mult a).factorial:ℂ)⁻¹) •
    actualFullBankOrderedProd odd (flagged++corrections.flatten) I

def actualFullRestoredMarkCount {H:ℕ}
    (mult:actualFullOmittedRegular Γ F (H:=H)→ℕ):ℕ:=
  (∑l∈actualSelectedFlaggedRoster (actualFullActivityShape Γ) F,(Γ l).markedInput.length)+
    ∑a:actualFullOmittedRegular Γ F (H:=H),mult a*actualFullRegularMarkCount Γ a.1

/-- The true nonlinear source has at least TWO incoming marked
occurrences, regardless of their external label cardinal. Scalar
extraction is provided by actual short-root Taylor and mask
correction, never inferred simply because a Wick word is empty. -/
def actualFullNonlinearRegular {H:ℕ}(odd:ExtLabel→Bool)(a:ActualFullRegularTuple Γ H):
    ExternalBank (ExtLabel:=ExtLabel)(Out:=Out):=
  if 2≤actualFullRegularMarkCount Γ a then actualFullRegularTupleBank Γ odd a else fun _=>0

def actualFullNonlinearRestored {H:ℕ}(odd:ExtLabel→Bool)
    (mult:actualFullOmittedRegular Γ F (H:=H)→ℕ):ExternalBank (ExtLabel:=ExtLabel)(Out:=Out):=
  if 2≤actualFullRestoredMarkCount Γ F mult then actualFullRestoredPackingBank Γ F odd mult else fun _=>0

end Step17Source.Occupied.Marked
