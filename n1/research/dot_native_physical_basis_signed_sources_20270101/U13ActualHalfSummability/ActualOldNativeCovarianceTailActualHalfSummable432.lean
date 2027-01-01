import ActualOldNativeCovarianceTailActualHalfShell432
import ActualOldNativeDetHalfShellSummable432
import ActualOldNativeInverseAndOwnWindowCapsUnified432
import ActualOldNativeMidpointParentBoundUnified432
import ActualOldReversePhysicalAllWindowsUnified432
import ActualOldNativeSelectedCovarianceUnified432
import ActualOldNativeRatioResidualWeightedFromPhysicalGap432
import ActualOldNativeCovarianceTailHalfShell432
import ActualOldNativeDetTailActualWindowIntegralPrice432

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
  XuGap.ActualResolventExponential851 XuGap.ActualNativeInverseShell851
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

theorem actualOldNativeCovarianceTailActualHalfSummable432
    (hLfit:0<L)(hNM:N.val=L*M.val)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(hr:200≤r)
    (tree:Link N.val→Bool)(A:Rows Col R)(m M0 ρ B:ℝ)
    (hm:0<m)(hM:m<M0)(hρ:0<ρ)(hB:0≤B)
    (hL:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-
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
      K*(Real.exp (-σ*(r/25))*(B*K))≤1/(2*M0))
    (Aflat:Matrix Col Col ℝ)(Oflat:NativeWindowRoster Col)(i:Col):
    let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
    let G:=fullSelectedGram w A
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let σ:=min (ρ/2) (γ/4)
    let ε:=Real.exp (-σ*(r/25))*(B*K)
    let Ecap:=B*(K*ε)
    let S:=Real.exp ((σ/4)*(L:ℝ)/(L:ℝ))*nativeShellConstant ((σ/4)/(L:ℝ))
    let f:=fun k:ℕ=>(∑p:Fin k→Col,
      Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 G Aflat O Oflat (.covarianceTail i k p)| *
      Real.exp (σ/4*actualOldNativeDetWordDistance432 d i i k p))
    Real.sqrt Ecap*S≤1/2 →
    Summable f ∧ (∑'k:ℕ,f k)≤2*Real.sqrt Ecap:=by
  classical
  let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
  let G:=fullSelectedGram w A
  let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
  let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
  let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
  let σ:=min (ρ/2) (γ/4)
  let ε:=Real.exp (-σ*(r/25))*(B*K)
  let Ecap:=B*(K*ε)
  let S:=Real.exp ((σ/4)*(L:ℝ)/(L:ℝ))*nativeShellConstant ((σ/4)/(L:ℝ))
  have hMp:=hm.trans hM
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hσ:0<σ:=lt_min (by linarith) (by linarith)
  have hE:=actualOldNativeRatioResidualWeightedFromPhysicalGap432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hM hρ hB hL hU haR haC hSmall
  have hE':actualOldNativeWeightBoth432 d σ (G*actualSymCovariance G O-1) Ecap:=hE
  have hE0:0≤Ecap:=(Finset.sum_nonneg (fun j _=>weightAbsNonneg d σ (G*actualSymCovariance G O-1) i j)).trans (hE'.1 i)
  have hShell:∀i:Col,∑j:Col,Real.exp (-(σ/4)*d i j)≤S:=fun i=>
    actualOldNativeColumnShell432 N M L hLfit hNM (σ/4) (by linarith) i
  have hS:0≤S:=(Finset.sum_nonneg (fun j _=>Real.exp_nonneg (-(σ/4)*d i j))).trans (hShell i)
  dsimp only
  intro hHalf
  apply actualOldNativeDetHalfShellSummable432 _ _ _ (by positivity) (by positivity) hHalf
  · intro k
    exact Finset.sum_nonneg fun p _=>by positivity
  · intro k
    exact actualOldNativeCovarianceTailActualHalfShell432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hM hρ hB hL hU haR haC hSmall Aflat Oflat i k
end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeCovarianceTailActualHalfSummable432
