import ActualOldNativeRatioLinearFromPhysicalGap432
import ActualOldNativeGramUpperFromWeightedUnified432
import ActualOldNativeRatioLinearResidual432
import ActualOldNativeInverseAndOwnWindowCapsUnified432
import ActualOldNativeMidpointParentBoundUnified432
import ActualOldReversePhysicalAllWindowsUnified432
import ActualOldNativeSelectedCovarianceUnified432
import ActualOldNativeRatioResidualCap432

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
  XuGap.ActualResolventExponential851 XuGap.ActualSelectedWindowMean851
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ)
local instance b1LinearCanonN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1LinearCanonM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1LinearCanonMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
variable {Seed R:Type}[Fintype Seed][Fintype R]
local instance b1LinearCanonActive (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool) :
    DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree) := Classical.decEq _

theorem actualOldNativeCanonicalRatioLinearFromWeightedFloor432
    (hLfit:0<L)(hNM:N.val=L*M.val)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(hr:200≤r)
    (tree:Link N.val→Bool)(A:Rows Col R)(m ρ B:ℝ)
    (hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)
    (hL:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-
      m•(1:Matrix Col Col ℝ)).PosSemidef)
    (haR:∀i,∑j,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)
    (haC:∀j,∑i,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)
    (j:Col→ℝ)(J:ℝ)(hJ:0≤J)(hJcap:∀i,|j i|≤J):
    let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
    let G:=fullSelectedGram w A
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    let M0:=B+2
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let σ:=min (ρ/2) (γ/4)
    let ε:=Real.exp (-σ*(r/25))*(B*K)
    ∀i,|(G*ᵥactualFullMean G O j+j) i|≤B*(ε*K)*J:=by
  classical
  have hM:m<B+2:=by linarith
  have hU:=actualOldNativeGramUpperFromWeighted432 N M L sites r tree A ρ B hρ.le haR haC
  exact actualOldNativeRatioLinearFromPhysicalGap432 N M L hLfit hNM sites r hr tree A m (B+2) ρ B
    hm hM hρ hB hL hU haR haC j J hJ hJcap
end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioLinearFromWeightedFloor432
