import CanonicalBlocks.Source

/-! The literal raw three-list coefficient and exterior transfer, with the inherited correction kept off the orthogonal cap. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948 GroupedPaths
open scoped Matrix
variable {F : Type} [Fintype F] [DecidableEq F]
    (Pplus J Pminus P M : Matrix F F ℂ)
open ActualWickOrderedRecords851 ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
open ActualExteriorCoefficientRead851 ActualWickLetterWeight851
variable (p : List (ActualSlots F))
    (earlier : ∀ i ∈ p, actualSide i ≠ .comparison) (w : List (F × Bool))

include earlier in
theorem before_comparison (i : ActualSlots F) (hi : i ∈ p) (t : ActualSlots F) :
    original Pplus J Pminus P M i t = physicalPair Pplus J Pminus P M i t := by
  exact if_neg fun h => earlier i hi h.1

include earlier in
theorem physical_output {V : Type} [AddCommGroup V] [Module ℂ V] (o : ActualSlots F → V) :
    recordsValue o (original Pplus J Pminus P M) (actualWickRecords (p ++ w.map (inject F))) =
    ((reduce w).map fun u =>
      u.1 • recordsValue o (physicalPair Pplus J Pminus P M)
        (actualWickRecords (p ++ u.2.map (inject F)))).sum :=
  prefix_output (realization Pplus J Pminus P M) p
    (before_comparison Pplus J Pminus P M p earlier) w o

variable {Y : Type} [LinearOrder Y] (O : ActualSlots F → List Y)
    (a : ActualSlots F → Y → ℂ) (y : Finset Y)

include earlier in
theorem physical_read :
    actualTableRead O a (original Pplus J Pminus P M) (p ++ w.map (inject F)) y =
    ((reduce w).map fun u =>
      u.1 * actualTableRead O a (physicalPair Pplus J Pminus P M) (p ++ u.2.map (inject F)) y).sum :=
  prefix_read (realization Pplus J Pminus P M) p
    (before_comparison Pplus J Pminus P M p earlier) w O a y

variable (hT : Pplusᵀ = Pplus) (hJ : Jᵀ = -J)
    (hcomm : Pminus * J = J * Pminus) (hcomp : Pminus * Pplus = 0)

include earlier hT hJ hcomm hcomp in
theorem corrected_read :
    actualTableRead O a (fun i t => orderedTable Pplus J Pminus P M i t - correctionAt P i t)
      (p ++ w.map (inject F)) y =
    ((reduce w).map fun u =>
      u.1 * actualTableRead O a (physicalPair Pplus J Pminus P M) (p ++ u.2.map (inject F)) y).sum := by
  simp_rw [← off_cap Pplus J Pminus P M hT hJ hcomm hcomp]
  exact physical_read Pplus J Pminus P M p earlier w O a y

include earlier hT hJ hcomm hcomp in
theorem intact_read (hp : P.conjTranspose = P) (idp : P*P = P) :
    actualTableRead O a (orderedTable Pplus J Pminus P M) (p ++ w.map (inject F)) y =
    ((reduce w).map fun u =>
      u.1 * actualTableRead O a (physicalPair Pplus J Pminus P M) (p ++ u.2.map (inject F)) y).sum := by
  have e := physical_read Pplus J Pminus P M p earlier w O a y
  rw [on_cap Pplus J Pminus P M hT hJ hcomm hcomp hp idp] at e
  exact e

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.before_comparison
#print axioms XuGap.CanonicalBlocks.physical_output
#print axioms XuGap.CanonicalBlocks.physical_read
#print axioms XuGap.CanonicalBlocks.corrected_read
#print axioms XuGap.CanonicalBlocks.intact_read
