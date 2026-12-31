import ActualFirstFlatSelectedTreeRowReentry432
import ActualFirstFlatSignedFinalRoot432
import ActualFirstFlatSignedDFRootGradient432

/-! Final actual measured flat table determinant under permitted
tree-only tags. This uses the literal rebuilt flat protected table,
the all-H derivative sources and true physical root receipt.
Remaining premises are actual parent route incidence for each
tree and actual per-record normalized K1 identity, not a
numerical Gram congruence or a fitted row matrix. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable (N M:ℕ+)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
  (D:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)

theorem actualFirstMeasuredFlatPermittedTagDet432
    (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(v:ActualPhysicalRowScalars)
    (cutFine:Paper.Lattice (N*2))(cutOut:Paper.Lattice M)(centerOut:Paper.Lattice M)
    (R:ℕ)(w:ActualFirstSignedChannel432→ℝ)(r:ℝ)(radius:ℕ)
    (T S:ActualStationaryPaperTree (N*2))
    (hTS:ActualPermittedSameRoot432 T S)(hS:ActualPermittedTreePrefix432 S)
    (hST:ActualPermittedSameRoot432 S T)(hT:ActualPermittedTreePrefix432 T)
    (hTree:ActualFirstHardTreeParentReceipt432 (M:=M) step.L cutN S)
    (hRooted:∀h b,ActualFirstFlatMeasuredRootedReceipt432 N cutN
      (actualFirstFlatBondRecord432 N (D.data h b)))
    (hFT:∀h p,actualCompoundSelectedRow N M step.L (actualFirstEmptySeeds432 M)
      cutN r (actualFirstFlatTreeMask432 N T)
      (actualFirstSignedFineParentPotential432 N cutFine (cutN+1) R h) p=true)
    (hBT:∀h b,actualCompoundSelectedRow N M step.L (actualFirstEmptySeeds432 M)
      cutN r (actualFirstFlatTreeMask432 N T)
      (actualFirstSignedNoiseParentPotential432 N M (cutN+1)
        (actualFirstMeasuredReferencePotentialB432 N M D) h) b=true)
    (hFS:∀h p,actualCompoundSelectedRow N M step.L (actualFirstEmptySeeds432 M)
      cutN r (actualFirstFlatTreeMask432 N S)
      (actualFirstSignedFineParentPotential432 N cutFine (cutN+1) R h) p=true)
    (hBS:∀h b,actualCompoundSelectedRow N M step.L (actualFirstEmptySeeds432 M)
      cutN r (actualFirstFlatTreeMask432 N S)
      (actualFirstSignedNoiseParentPotential432 N M (cutN+1)
        (actualFirstMeasuredReferencePotentialB432 N M D) h) b=true):
    (actualFirstMeasuredFlatGram432 N M hc sc v cutFine cutOut centerOut
      R w D r radius (actualFirstFlatTreeMask432 N T)).det=
    (actualFirstMeasuredFlatGram432 N M hc sc v cutFine cutOut centerOut
      R w D r radius (actualFirstFlatTreeMask432 N S)).det:=by
  unfold actualFirstMeasuredFlatGram432
  apply actualFirstFlatPermittedTagDet432 N M step.L _ _ _ _ cutN r radius
    T S hTS hS hST hT _ _ hFT hBT hFS hBS
  · intro h p c u hu
    exact actualFirstAllHMeasuredFlatDFGradient432 N M hc sc step v cutFine cutN
      cutOut (cutN+1) centerOut R h p c u
  · intro h b c u hu
    exact actualFirstAllHMeasuredFlatDqRootZero432 N M step hNM cutN Ucopy D
      S hTree hRooted h b c u hu

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstMeasuredFlatPermittedTagDet432
