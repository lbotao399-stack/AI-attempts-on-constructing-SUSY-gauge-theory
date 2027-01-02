import ActualOldNativeGramUpperFromWeightedUnified432
import ActualOldNativeWindowResidualSmallness432
import ActualOldNativeRatioResidualWeightedFromPhysicalGap432
import ActualOldNativeRatioPhysicalHalfChain432
import ActualOldNativeRatioHalfCanonicalRadius432
import ActualOldNativeCanonicalCovarianceLargeWindow432

/-! Original actual full covariance large-window source with no independent
Gram ceiling or inverse/defect row callbacks. The true weighted full
selected Gram row/column estimates and actual floor imply all these via
the exact original physical midpoint shell and own-window inverse.
The window radius choice is independent of period and row roster, once
L and genuine physical floor/weight constants are fixed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeInverseShell851
open Matrix XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPrincipalPathPower851 XuGap.ActualPhysicalWindowDecay851
  XuGap.ActualResolventExponential851 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851
open XuGap.ActualRatioHalfWeightChain851 XuGap.ActualSelectedCovarianceDerived851
open scoped Matrix BigOperators
variable (N M:ℕ+)(L:ℕ)
local instance b1RareHalfCapsN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RareHalfCapsM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1RareHalfCapsMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L

variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local instance b1RareHalfCapsActive : DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree):=Classical.decEq _
variable (A:XuGap.Sprint19.Rows (ActualOldOrdinaryNativeCol432 N) R)
local notation "w" => actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "G" => fullSelectedGram w A
theorem actualOldNativeCanonicalRatioRareHalfCaps432
    (hLfit:0<L)(hNM:N.val=L*M.val)(m ρ B:ℝ)
    (hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)
    (hr:Classical.choose (actualOldNativeRatioHalfCanonicalRadius432 L m ρ B hm hm1 hρ hB)≤r)
    (hL:(G-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (haR:∀i,∑j,weightAbs d ρ G i j≤B)
    (haC:∀j,∑i,weightAbs d ρ G i j≤B):
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    let M0:=B+2
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let σ:=min (ρ/2) (γ/4)
    let η:=σ/4
    let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let ε:=Real.exp (-σ*(r/25))*(B*K)
    let δ:=Real.sqrt (B*(K*ε))*actualOldNativeRatioHalfShell432 L η
    rowCap (halfWeight d η (G*actualSymCovariance G O-1)) δ∧
    colCap (halfWeight d η (G*actualSymCovariance G O-1)) δ∧
    rowCap (halfWeight d η G) (Real.sqrt B*actualOldNativeRatioHalfShell432 L η)∧
    colCap (halfWeight d η G) (Real.sqrt B*actualOldNativeRatioHalfShell432 L η):=by
  classical
  let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
  let M0:=B+2
  let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
  let σ:=min (ρ/2) (γ/4)
  let η:=σ/4
  let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
  let ε:=Real.exp (-σ*(r/25))*(B*K)
  have hs:=Classical.choose_spec (actualOldNativeRatioHalfCanonicalRadius432 L m ρ B hm hm1 hρ hB)
  have hs':K*ε≤1/(2*M0)∧Real.sqrt (B*(K*ε))*actualOldNativeRatioHalfShell432 L η≤1/2:=hs.2 r hr
  have hMp:0<M0:=by dsimp [M0];linarith
  have hM:m<M0:=by dsimp [M0];linarith
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hσ:0<σ:=lt_min (by positivity) (by positivity)
  have hη:0<η:=by dsimp [η]; positivity
  have hK:0≤K:=by
    have hShell:0≤actualOldNativeInverseShellCap432 L γ:=by
      unfold actualOldNativeInverseShellCap432
      apply mul_nonneg (Real.exp_nonneg _)
      unfold nativeShellConstant
      exact tsum_nonneg (fun _=>by positivity)
    dsimp [K,splitConstant,splitAlpha]
    have hl:0≤Real.log (1+B/M0):=Real.log_nonneg hW
    positivity
  have hε:0≤ε:=by dsimp [ε];positivity
  have hU:=actualOldNativeGramUpperFromWeighted432 N M L sites r tree A ρ B hρ.le haR haC
  have hE:actualOldNativeWeightBoth432 d σ (G*actualSymCovariance G O-1) (B*(K*ε)):=actualOldNativeRatioResidualWeightedFromPhysicalGap432 N M L hLfit hNM sites r
    (hs.1.trans hr) tree A m M0 ρ B hm hM hρ hB hL hU haR haC hs'.1
  have hρσ:σ≤ρ:=(min_le_left _ _).trans (by linarith)
  have hmono (i j:Col):weightAbs d σ G i j≤weightAbs d ρ G i j:=by
    unfold weightAbs
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρσ (show 0≤d i j from dist_nonneg))) (abs_nonneg _)
  have hA:actualOldNativeWeightBoth432 d σ G B:=⟨
    fun i=>(Finset.sum_le_sum (fun j _=>hmono i j)).trans (haR i),
    fun j=>(Finset.sum_le_sum (fun i _=>hmono i j)).trans (haC j)⟩
  have heq:4*η=σ:=by dsimp [η];ring
  rw [←heq] at hA hE
  have hEr:=actualOldNativeRatioHalfRows432 N M L hLfit hNM η (B*(K*ε)) hη
    (by positivity) (G*actualSymCovariance G O-1) hE
  have hAr:=actualOldNativeRatioHalfRows432 N M L hLfit hNM η B hη hB G hA
  exact ⟨hEr.1,hEr.2,hAr.1,hAr.2⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioRareHalfCaps432
