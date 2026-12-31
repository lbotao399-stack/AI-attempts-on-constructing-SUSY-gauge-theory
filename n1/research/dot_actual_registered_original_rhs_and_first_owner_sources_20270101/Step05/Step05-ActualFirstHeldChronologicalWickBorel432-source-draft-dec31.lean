import Step05ActualFirstHeldWeightedWickBorel432
import Step05ActualFirstRawCenteredScalarBorel432
import Step05ActualFirstComparisonOrderedSymbolBorel432
import Step05ActualFirstHeldExteriorProductsBorel432

/-! Actual complete three-list source Borel reentry. The literal
weighted branch is its true O/C assignment vector, not a numerical
coefficient oracle. Rebind by exact dependent-label equivalence
when continuation selects two orientations, before coefficient read. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 MeasureTheory
open scoped BigOperators
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N M:ℕ+}
variable (raw:Z→Paper.Grassmann N)(old:Z→InheritedPhysicalExt N)
variable (comparison:Z→List (List (PhysicalComparisonTerm (Slot N))))
variable (Pplus J Pc Pminus P M0 Mc:ActualHeldPathFamily Z (Slot N) (Slot N))
variable (Ep:ActualHeldPathFamily Z (Slot M) (Slot N))
variable (Eh:ActualHeldPathFamily Z (Slot N) (Slot M))

/-- Physically generated branch coefficient; a product of the three
already centered/canonical complete numerical source coefficients. -/
theorem actualFirstThreeListBranchScalarBorel432
    (hr:∀A:Finset (Slot N),Measurable (fun z=>actualOutputCoefficient A (actualWholeRawCentered N (raw z))))
    (ho:actualHeldExteriorBorel432 old)
    (hc:∀C:Finset (SignedSlot (Slot N)),Measurable (fun z=>actualOutputCoefficient C
      (actualWholeComparisonSymbol (comparison z))))
    (A:Finset (Slot N))(B C:Finset (SignedSlot (Slot N))):
    Measurable (fun z=>actualThreeListBranchScalar (raw z) (old z) (comparison z) A B C):=by
  exact ((hr A).mul (ho B)).mul (hc C)

theorem actualFirstCompleteWeightedPhysicalPathSourceBorel432
    (h:ℝ)
    (hr:∀A:Finset (Slot N),Measurable (fun z=>actualOutputCoefficient A (actualWholeRawCentered N (raw z))))
    (ho:actualHeldExteriorBorel432 old)
    (hc:∀C:Finset (SignedSlot (Slot N)),Measurable (fun z=>actualOutputCoefficient C
      (actualWholeComparisonSymbol (comparison z))))
    (hOp:actualHeldPathBorel432 (actualHeldOpenPath432 Pplus J Pc Pminus P Ep Eh))
    (hCp:actualHeldPathBorel432 (actualHeldContinuedPairPath432 Pplus J Pc Pminus P M0 Mc)):
    actualHeldExteriorBorel432 (fun z=>actualCompleteWeightedPhysicalPathSource (raw z) (old z) (comparison z)
      (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (M0.at z) (Mc.at z) (Ep.at z) (Eh.at z) h):=by
  have hRebind:∀A B C z,
      actualBranchWeightedPathVector A B C (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z)
        (P.at z) (M0.at z) (Mc.at z) (Ep.at z) (Eh.at z) h=
      actualWeightedPathVector (actualThreeListBranchKey A B C)
        ((actualHeldOpenPath432 Pplus J Pc Pminus P Ep Eh).at z)
        ((actualHeldContinuedPairPath432 Pplus J Pc Pminus P M0 Mc).at z) h:=by
    intro A B C z
    unfold actualBranchWeightedPathVector
    apply actualFirstWeightedPathVectorSignedRebind432
    · rw [actualHeldOpenPathAt432]
    · exact (actualHeldContinuedPairPathSigned432 Pplus J Pc Pminus P M0 Mc z).symm
  classical
  intro out
  simp only [actualCompleteWeightedPhysicalPathSource,map_sum,map_smul,smul_eq_mul]
  apply Finset.measurable_sum
  intro A _
  apply Finset.measurable_sum
  intro B _
  apply Finset.measurable_sum
  intro C _
  simp_rw [hRebind A B C]
  exact (measurable_const.mul (actualFirstThreeListBranchScalarBorel432 raw old comparison hr ho hc A B C)).mul
    (actualFirstHeldWeightedPathVectorBorel432
      (actualThreeListBranchKey A B C) _ _ h out hOp hCp)

/-- The composed physical path Borel requirements follow from
actual primitive fixed-label coefficient functions, not a new
arbitrary measurable output vector. -/
theorem actualFirstCompleteWeightedPhysicalPathPrimitiveBorel432
    (h:ℝ)
    (hr:∀A:Finset (Slot N),Measurable (fun z=>actualOutputCoefficient A (actualWholeRawCentered N (raw z))))
    (ho:actualHeldExteriorBorel432 old)
    (hc:∀C:Finset (SignedSlot (Slot N)),Measurable (fun z=>actualOutputCoefficient C
      (actualWholeComparisonSymbol (comparison z))))
    (hpp:actualHeldPathBorel432 Pplus)(hj:actualHeldPathBorel432 J)(hpc:actualHeldPathBorel432 Pc)
    (hpm:actualHeldPathBorel432 Pminus)(hp:actualHeldPathBorel432 P)
    (hm:actualHeldPathBorel432 M0)(hmc:actualHeldPathBorel432 Mc)
    (he:actualHeldPathBorel432 Ep)(hh:actualHeldPathBorel432 Eh):
    actualHeldExteriorBorel432 (fun z=>actualCompleteWeightedPhysicalPathSource (raw z) (old z) (comparison z)
      (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (M0.at z) (Mc.at z) (Ep.at z) (Eh.at z) h):=
  actualFirstCompleteWeightedPhysicalPathSourceBorel432 raw old comparison Pplus J Pc Pminus P M0 Mc Ep Eh
    h hr ho hc (actualHeldOpenPathBorel432 _ _ _ _ _ _ _ hpp hj hpc hpm hp he hh)
    (actualHeldContinuedPairPathBorel432 _ _ _ _ _ _ _ hpp hj hpc hpm hp hm hmc)


end
end Step17Source.Occupied.Marked
