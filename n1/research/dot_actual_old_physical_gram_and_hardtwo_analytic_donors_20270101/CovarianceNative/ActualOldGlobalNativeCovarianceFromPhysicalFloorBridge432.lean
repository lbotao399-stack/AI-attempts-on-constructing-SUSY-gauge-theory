import ActualOldGlobalNativeCovarianceFromPhysicalGap432
import ActualOldSelectedGramDecisionBridge432

/-! Exact ORIGINAL OLD native full covariance from actual selected
physical gap and weighted row capacities. Same B7 active windows,
U13 true full physical own-window roster, no independent inverse,
no hard2 geometry. Original active compression is after full Gram
with every boundary row retained. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPrincipalPathPower851 XuGap.ActualPhysicalWindowDecay851
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedCovarianceDerived851 XuGap.ActualRowColQuadratic851
  XuGap.ActualResolventExponential851
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
variable {Seed R:Type}[Fintype Seed][Fintype R]
local instance (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool) :
    DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree) := Classical.decEq _

theorem actualOldGlobalNativeCovarianceFromPhysicalFloorBridge432
    (hLfit:0<L)(hNM:N.val=L*M.val)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(hr:200≤r)
    (tree:Link N.val→Bool)(A:Rows Col R)(m M0 ρ B y:ℝ)
    (hm:0<m)(hM:m<M0)(hρ:0<ρ)(hB:0≤B)(hy:0<y)
    (hLC:(@fullSelectedGram (ActualOldOrdinaryActiveCol432 N M L sites r tree) Col R
      (Classical.decEq _) _ (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-
      m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hU:(M0•(1:Matrix Col Col ℝ)-
      fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A).PosSemidef)
    (haR:∀i,∑j,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)
    (haC:∀j,∑i,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)
    (hSmall:
      let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
      let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
      let σ:=min (ρ/2) (γ/4)
      K*(Real.exp (-σ*(r/25))*(B*K))≤1/(2*M0)):
    let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
    let C:=w.cov A
    let Q:=y⁻¹•C⁻¹
    C.PosDef ∧ Q.PosDef ∧ (y•Q)*C=1:=by
  have hL:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-
      m•(1:Matrix Col Col ℝ)).PosSemidef:=by
    rw [actualOldSelectedGramDecisionInvariant432 N M L sites r tree A
      (inferInstance:DecidableEq Col) (Classical.decEq _)]
    exact hLC
  exact actualOldGlobalNativeCovarianceFromPhysicalGap432 N M L hLfit hNM sites r hr tree A
    m M0 ρ B y hm hM hρ hB hy hL hU haR haC hSmall

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldGlobalNativeCovarianceFromPhysicalFloorBridge432
