import ActualFirstMeasuredFlatPermittedTagDet432
import ActualPermittedCompoundForestLinkRoster432

/-! Actual first flat measured determinant for two genuine
generated original MID block tags, SAME fixed actual hard
coordinate-order channel and SAME literal predictor table.
No external forest, derivative, parent-selection or numerical
Gram premise. The only geometric size condition is admitted
nontrivial output period. Native source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable (N M:ℕ+){I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
  (D:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)

theorem actualFirstMeasuredFlatGeneratedTreeDet432
    (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(v:ActualPhysicalRowScalars)
    (cutFine:Paper.Lattice (N*2))(cutOut:Paper.Lattice M)(centerOut:Paper.Lattice M)
    (R:ℕ)(w:ActualFirstSignedChannel432→ℝ)(r:ℝ)(radius:ℕ)
    (hardTag:ActualFixedHardTreeTag432 N)
    (tagT tagS:ActualPermittedMIDTreeTag432 M)(hM:1<M.val):
    let T:=actualPermittedCompoundForest432 N M step.L step.hL hNM cutN hardTag tagT
    let S:=actualPermittedCompoundForest432 N M step.L step.hL hNM cutN hardTag tagS
    (actualFirstMeasuredFlatGram432 N M hc sc v cutFine cutOut centerOut
      R w D r radius (actualFirstFlatTreeMask432 N T)).det=
      (actualFirstMeasuredFlatGram432 N M hc sc v cutFine cutOut centerOut
        R w D r radius (actualFirstFlatTreeMask432 N S)).det:=by
  dsimp
  apply actualFirstMeasuredFlatPermittedTreeDet432 N M step hNM cutN Ucopy D
    hc sc v cutFine cutOut centerOut R w r radius
  · exact actualPermittedCompoundForestPrefix432 N M step.L step.hL hNM cutN hardTag tagT
  · exact actualPermittedCompoundForestPrefix432 N M step.L step.hL hNM cutN hardTag tagS
  · exact actualPermittedCompoundForestTrueParent432 N M step.L step.hL hNM cutN hardTag tagT
  · exact actualPermittedCompoundForestTrueParent432 N M step.L step.hL hNM cutN hardTag tagS
  · exact hM

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstMeasuredFlatGeneratedTreeDet432
