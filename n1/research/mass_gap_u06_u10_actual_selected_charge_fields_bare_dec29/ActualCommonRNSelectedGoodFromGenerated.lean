import XuGap.ActualCommonRNSelectedBareFromOddState
import XuGap.ActualCommonRNSelectedGood
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H W L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution (Bool×W))
  (A:ActualOriginalPoincareFiber (L:=L) S) (a:L→*Module.End ℂ W) (z:L)
  (hBare:ActualPrimaryBareFiber F A a z)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hRank:∀ v:H,S.cut 0 v=⟪(F.vacuum:H),v⟫_ℂ•(F.vacuum:H))
include hBare hDense hRank in
/-- The actual selected generated module and literal common zero-energy
rank-one projection supply all pure physical sector properties, with
no independently assumed invariant span. -/
theorem actualRNSelectedGoodFromGenerated:
    ActualSelectedFiberSource F A.action a z:=by
  have hInv:∀ v:H,(∀ x:Momentum,S.U (splitPosition x) v=v)→v∈Submodule.span ℂ ({(F.vacuum:H)}:Set H):=by
    intro v hv
    have hc:S.cut 0 v=v:=by
      apply actualSectorsCut_of_fixed
      intro x
      simpa only [actualJointMeasure_splitVector] using hv (jointVector x)
    rw [←hc,hRank]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  exact (hBare.rankOne hDense hInv).good
#print axioms XuGap.actualRNSelectedGoodFromGenerated
end XuGap
