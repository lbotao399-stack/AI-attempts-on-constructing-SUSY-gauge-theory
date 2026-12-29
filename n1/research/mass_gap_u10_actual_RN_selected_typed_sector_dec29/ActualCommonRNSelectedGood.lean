import XuGap.ActualCommonRNSelectedBare
noncomputable section
open Filter Topology Set
namespace XuGap
variable {H W L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution (Bool×W))
  (A:ActualOriginalPoincareFiber (L:=L) S) (a:L→*Module.End ℂ W) (z:L)
  (hBare:ActualPrimaryBareFiber F A a z)

include hBare in
/-- Same actual reconstructed compact word roster and Eq12 rank-one
cut imply true pure selected sector. No independent purity or separate
invariant-ground premise is introduced. Apply to actualRNSelectedBare
from finite columns and same actual spectral momentum register. -/
theorem actualRNSelectedGood (w:ℕ→List (F.fields univ))
    (hDense:Dense (↑(Submodule.span ℂ (range (fun n=>(F.word (w n):H)))):Set H))
    (hWord:∀ n,S.cut 0 (F.word (w n))∈Submodule.span ℂ ({(F.vacuum:H)}:Set H)):
    ActualSelectedFiberSource F A.action a z:=by
  have hD:=actualOriginalWordCountable_dense F w hDense
  have hR:=actualSectorsRankOne_of_denseSpan S (F.vacuum:H) (fun n=>(F.word (w n):H)) hDense hWord
  have hInv:∀ v:H,(∀ x:Momentum,S.U (splitPosition x) v=v)→v∈Submodule.span ℂ ({(F.vacuum:H)}:Set H):=by
    intro v hv
    have hc:S.cut 0 v=v:=by
      apply actualSectorsCut_of_fixed
      intro x
      simpa only [actualJointMeasure_splitVector] using hv (jointVector x)
    simpa only [hc] using hR v
  exact (hBare.rankOne hD hInv).good

#print axioms XuGap.actualRNSelectedGood
end XuGap
