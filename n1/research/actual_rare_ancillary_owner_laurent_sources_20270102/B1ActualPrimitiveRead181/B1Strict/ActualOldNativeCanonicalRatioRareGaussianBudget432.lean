import ActualOldNativeSelectedCovarianceRowPrice432
import ActualOldNativeCanonicalRatioRareHalfCaps432
import ActualOldNativeInverseAndOwnWindowCapsUnified432
import ActualOldNativeCanonicalCovarianceLargeWindow432
/-! Original actual native window moment from genuine full selected
Gram weighted row/column price and floor. The same physical midpoint
O supplies true inverse rows, same covariance, E halfweights, actual
used principal Q and Gaussian. No independently fitted inverse/cov. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851
 XuGap.ActualPrincipalPathPower851 XuGap.ActualPhysicalWindowDecay851 XuGap.ActualResolventExponential851
 XuGap.ActualRatioHalfWeightChain851
open Matrix MeasureTheory
open scoped Matrix BigOperators ENNReal
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1RareMomBudgetN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1RareMomBudgetM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1RareMomBudgetMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "I"=>ActualOldOrdinaryActiveCol432 N M L sites r tree
local instance b1RareMomBudgetI:DecidableEq I:=Classical.decEq _
local notation "w"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "O"=>actualOldReversePhysicalAllWindows432 (N:=N) L r
local notation "d"=>actualOldNativeColumnDist432 N M L
set_option maxHeartbeats 3000000
variable (m ρ B:ℝ)
local notation "M0"=>(B+2)
local notation "γ"=>splitRate ρ (1+B/M0) ((M0-m)/M0)
local notation "Kinv"=>(M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ)
local notation "K"=>(Kinv+1)
local notation "σ"=>min (ρ/2) (γ/4)
local notation "η"=>σ/4
local notation "a"=>Real.sqrt B*actualOldNativeRatioHalfShell432 L η
local notation "ε"=>Real.exp (-σ*(r/25))*(B*Kinv)
local notation "δ"=>Real.sqrt (B*(Kinv*ε))*actualOldNativeRatioHalfShell432 L η

theorem actualOldNativeCanonicalRatioRareGaussianBudget432 (A:Rows Col R)
    (hLfit:0<L)(hNM:N.val=L*M.val)(hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)
    (hr:Classical.choose (actualOldNativeRatioHalfCanonicalRadius432 L m ρ B hm hm1 hρ hB)≤r)
    (hrC:Classical.choose (actualOldNativeCanonicalCovarianceLargeWindowRadius432 L m ρ B hm hm1 hρ hB)≤r)
    (y:ℝ)(hy:0<y)
    (hFloor:((fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A)-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hR:∀i,∑k,weightAbs d ρ (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i k≤B)(hCol:∀k,∑i,weightAbs d ρ (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i k≤B):
    ((w).cov A).PosDef ∧ 0<γ ∧ 0<η ∧ 0<K ∧ 0≤a ∧
      actualOldNativeWeightBoth432 d (γ/2) (actualRtilde (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) O 0) K ∧
      rowCap (halfWeight d η ((fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A)*actualSymCovariance (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) O-1)) δ ∧
      colCap (halfWeight d η ((fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A)*actualSymCovariance (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) O-1)) δ ∧
      rowCap (halfWeight d η (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A)) a ∧ colCap (halfWeight d η (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A)) a:=by
  have hm0:m<M0:=by linarith
  have hMp:0<M0:=by linarith
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hσ:0<σ:=lt_min (by positivity) (by positivity)
  have hη:0<η:=by positivity
  have hK0:0≤Kinv:=by
    have hShell:0≤actualOldNativeInverseShellCap432 L γ:=by
      unfold actualOldNativeInverseShellCap432
      apply mul_nonneg (Real.exp_nonneg _)
      unfold nativeShellConstant
      exact tsum_nonneg (fun _=>by positivity)
    unfold splitConstant splitAlpha
    have hl:0≤Real.log (1+B/M0):=Real.log_nonneg hW
    positivity
  have hK:0<K:=by linarith
  have ha:0≤a:=by
    apply mul_nonneg (Real.sqrt_nonneg _)
    unfold actualOldNativeRatioHalfShell432
    apply mul_nonneg (Real.exp_nonneg _)
    unfold nativeShellConstant
    exact tsum_nonneg (fun _=>by positivity)
  have hU:=actualOldNativeGramUpperFromWeighted432 N M L sites r tree A ρ B hρ.le hR hCol
  have hInv:=actualOldNativeInverseAndOwnWindowCaps432 N M L hLfit hNM (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) O m M0 0 ρ B hm hm0 (by norm_num) hρ hB hFloor hU hR
  have hOwn:actualOldNativeWeightBoth432 d (γ/2) (actualRtilde (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) O 0) K:=by
    have h1:actualOldNativeWeightBoth432 d (γ/2) (actualRtilde (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) O 0) Kinv:=by
      simpa only [actualOldNativeWeightBoth432,add_zero] using hInv.2
    exact ⟨fun i=>(h1.1 i).trans (by linarith),fun k=>(h1.2 k).trans (by linarith)⟩
  have hC:((w).cov A).PosDef:=(actualOldNativeCanonicalCovarianceFromWeightedFloor432 N M L sites r tree A hLfit hNM m ρ B y hm hm1 hρ hB hy hrC hFloor hR hCol).1
  have hhalf:=actualOldNativeCanonicalRatioRareHalfCaps432 N M L sites r tree A hLfit hNM m ρ B hm hm1 hρ hB hr hFloor hR hCol
  exact ⟨hC,hγ,hη,hK,ha,hOwn,hhalf.1,hhalf.2.1,hhalf.2.2.1,hhalf.2.2.2⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioRareGaussianBudget432
