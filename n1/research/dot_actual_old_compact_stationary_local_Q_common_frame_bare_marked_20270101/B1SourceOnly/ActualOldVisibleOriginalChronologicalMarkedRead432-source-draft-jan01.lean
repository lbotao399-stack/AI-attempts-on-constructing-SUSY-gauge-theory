import ActualOldVisibleBareActualMarkedJetRead432
import ActualOldFullLinearChronologicalCharge432

/-! Bind the retained physical bare read to the ORIGINAL complete regular
and restored linear chronological source, then the original short
scalar-extracted coefficient bank. All ordered tuple positions and
actual restored multiplicities are retained. No new G or phase-adjusted
bank is selected. The genuine original activity grade, coefficient
regularity and actual Fields(3) sample identification remain. -/
noncomputable section
open Filter Topology
open scoped BigOperators
open ReadingFit WeightTurn OrderedIndex
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualFlaggedCorrectionOwner851
namespace ActualOldVisiblePhysical432

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {E O Site Label Field : Type}
  [Fintype E] [LinearOrder E] [Fintype O] [LinearOrder O]
  [DecidableEq Site] [Fintype Label] [DecidableEq Label]
local notation "Bank" => ExternalBank (ExtLabel:=E) (Out:=O)

variable (flags : Field → Finset Site) (support : Finset Site)
variable (identity : Field) (hi : ActualGood (flags identity) support)
variable (Γ : ∀ U : Field, ActualGood (flags U) support →
    Label → ActualIntegratedFullActivity (Site:=Site) (ExtLabel:=E) (Out:=O))
variable (odd : E → Bool) (q : E → ZMod 4) (ch : O → ZMod 4)
variable {H : ℕ}
variable (R K : Type) [Fintype R] [Fintype K]
variable (regular : ∀ U h, R → ActualFullRegularTuple (Γ U h) H)
variable (flag : ∀ U, ActualGood (flags U) support → K → Finset Label)
variable (mult : ∀ U h k, actualFullOmittedRegular (Γ U h) (flag U h k) (H:=H) → ℕ)

def actualVisibleOriginalLinearBank432
    (U : Field) (h : ActualGood (flags U) support) : Bank :=
  actualOldFullLinearChronologicalBank432 (Γ U h) odd R K
    (regular U h) (flag U h) (mult U h)

theorem actualVisibleOriginalLinearBank_grade432
    (hΓ : ∀ U h l, actualOldExteriorCharge432 ch
      (∑ i ∈ (Γ U h l).labels, q i) (Γ U h l).value)
    (U : Field) (h : ActualGood (flags U) support) :
    actualOldMarkedBankGrade432 q ch
      (actualVisibleOriginalLinearBank432 flags support Γ odd R K regular flag mult U h) :=
  actualOldFullLinearChronologicalGrade432 (Γ U h) odd q ch (hΓ U h)
    R K (regular U h) (flag U h) (mult U h)

def actualVisibleOriginalShortGerm432 (short : Bool) (U : X → Field) :
    X → Bank :=
  fun z => actualChronologicalShortRegularReturn flags support identity hi
    (actualVisibleOriginalLinearBank432 flags support Γ odd R K regular flag mult)
    short (U z)

theorem actualVisibleOriginalShortGerm_grade432
    (hΓ : ∀ U h l, actualOldExteriorCharge432 ch
      (∑ i ∈ (Γ U h l).labels, q i) (Γ U h l).value)
    (short : Bool) (U : X → Field) (z : X) :
    actualOldMarkedBankGrade432 q ch
      (actualVisibleOriginalShortGerm432 flags support identity hi Γ odd R K regular flag mult short U z) :=
  actualOldChronologicalShortRegularGrade432 flags support identity hi
    (actualVisibleOriginalLinearBank432 flags support Γ odd R K regular flag mult)
    q ch (actualVisibleOriginalLinearBank_grade432 flags support Γ odd q ch R K regular flag mult hΓ)
    short (U z)

def actualVisibleOriginalChronologicalMarkedRead432
    (hΓ : ∀ U h l, actualOldExteriorCharge432 ch
      (∑ i ∈ (Γ U h l).labels, q i) (Γ U h l).value)
    (short : Bool) (U : X → Field)
    (m : ℕ) (x : X) (v : Fin m → X) (e : E)
    (l : ReadingFit.Word) (f : ReadingFit.Atom → O → ℂ) (norm : ℂ)
    (diff : ∀ o : Finset O, ContDiffAt ℝ m (fun z =>
      actualOutputCoefficient o
        (actualVisibleOriginalShortGerm432 flags support identity hi Γ odd R K regular flag mult short U z {e})) x)
    (spin : ∀ p o, ch o ≠ actualReadingFitAtomCharge432 p → f p o = 0)
    (eigen value : ℂ) (hEigen : actualOldQuarterCharacter432 (q e) = eigen)
    (sample : value = norm * iteratedFDeriv ℝ m (fun z =>
      actualBareTestRead432 l f
        (actualVisibleOriginalShortGerm432 flags support identity hi Γ odd R K regular flag mult short U z {e})) x v) :
    ActualBareMarkedRead value eigen l :=
  actualBareMarkedReadFromPhysicalJet432
    (actualVisibleOriginalShortGerm432 flags support identity hi Γ odd R K regular flag mult short U)
    q ch m x v e l f norm
    (Filter.Eventually.of_forall
      (actualVisibleOriginalShortGerm_grade432 flags support identity hi Γ odd q ch R K regular flag mult hΓ short U))
    diff spin eigen value hEigen sample

end ActualOldVisiblePhysical432
