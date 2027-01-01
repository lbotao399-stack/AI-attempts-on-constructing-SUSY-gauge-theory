import ActualOldNativeDetTailWeightedFromPhysicalGap432
import ActualOldNativeCovarianceTailSignedLog432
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

theorem actualOldNativeDetFullPhysicalCovariancePositive432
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
:
    let G:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    (actualSymCovariance G O).PosDef:=by
  classical
  let G:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A
  let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
  let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
  let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
  let σ:=min (ρ/2) (γ/4)
  let ε:=Real.exp (-σ*(r/25))*(B*K)
  have hMp:=hm.trans hM
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hσ:0<σ:=lt_min (by linarith) (by linarith)
  have hd:∀i j,d i j≥0:=fun _ _=>dist_nonneg
  have hInv:=actualOldNativeInverseAndOwnWindowCaps432 N M L hLfit hNM G O m M0 0 ρ B hm hM (by norm_num) hρ hB hL hU haR
  have hInvR:∀i,∑j,weightAbs d (γ/2) G⁻¹ i j≤K:=by simpa [K,γ] using hInv.1.1
  have hInvC:∀j,∑i,weightAbs d (γ/2) G⁻¹ i j≤K:=by simpa [K,γ] using hInv.1.2
  have hK:0≤K:=by
    let i:Col:=Classical.choice inferInstance
    exact (Finset.sum_nonneg (fun j _=>weightAbsNonneg d _ _ i j)).trans (hInvR i)
  have hIR:=actualWeightedToRowCol G⁻¹ d (γ/2) K (by positivity) hd hInvR hInvC
  have hh:=actualOldNativeDetTailWeightedFromPhysicalGap432 N M L hLfit hNM sites r hr tree A m M0 0 ρ B hm hM (by norm_num) hρ hB hL hU haR haC
  have hER:∀i,∑j,weightAbs d σ (actualDefect G O 0) i j≤ε:=by simpa [K,γ,σ,ε] using hh.2.1
  have hEC:∀j,∑i,weightAbs d σ (actualDefect G O 0) i j≤ε:=by simpa [K,γ,σ,ε] using hh.2.2
  have hD:=actualWeightedToRowCol (actualDefect G O 0) d σ ε hσ.le hd hER hEC
  have hFloor:=actualCovarianceFullBounds G m M0 K ε hm hM hK (by dsimp [ε];positivity) hL hU O hIR.1 hIR.2 hD.1 hD.2 hSmall
  exact actualPositiveFromFloor (actualSymCovariance G O) _ (by positivity) hFloor.1
end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetFullPhysicalCovariancePositive432
