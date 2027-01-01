import ActualOldNativeRatioHalfReserve432
/-! Original actual ratio quadratic chain: same physical window
covariance E, same full selected Gram terminal A, no independent
half-weight chain price. Exact finite ordered chain donor applies
without collapsing signs or repeated labels. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeInverseShell851
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalWindowResidual851
 XuGap.ActualSelectedCovarianceDerived851 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualPrincipalPathPower851 XuGap.ActualRowColQuadratic851
 XuGap.ActualRatioHalfWeightChain851
open scoped Matrix BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1ChainN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1ChainM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1ChainMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>Link N.val×Fin 3
local notation "d"=>actualOldNativeColumnDist432 N M L
theorem actualOldNativeRatioPhysicalHalfChain432(hL:0<L)(hNM:N.val=L*M.val)
    (η B ε:ℝ)(hη:0<η)(hB:0≤B)(hε:0≤ε)
    (A:Matrix Col Col ℝ)(O:NativeWindowRoster Col)
    (hA:actualOldNativeWeightBoth432 d (4*η) A B)
    (hE:actualOldNativeWeightBoth432 d (4*η) (A*actualSymCovariance A O-1) ε)
    (hSmall:Real.sqrt ε*actualOldNativeRatioHalfShell432 L η≤1/2):
    ∀k i,actualHalfChainRows (halfWeight d η (A*actualSymCovariance A O-1))
      (halfWeight d η A) k i≤(1/2:ℝ)^k*(Real.sqrt B*actualOldNativeRatioHalfShell432 L η):=by
  let E:=A*actualSymCovariance A O-1
  let S:=actualOldNativeRatioHalfShell432 L η
  have hS:0≤S:=by
    unfold S actualOldNativeRatioHalfShell432
    apply mul_nonneg (Real.exp_nonneg _)
    unfold nativeShellConstant
    exact tsum_nonneg (fun _=>by positivity)
  have hEr:=actualOldNativeRatioHalfRows432 N M L hL hNM η ε hη hε E hE
  have hAr:=actualOldNativeRatioHalfRows432 N M L hL hNM η B hη hB A hA
  have hEr':rowCap (halfWeight d η E) (1/2:ℝ):=fun i=>(hEr.1 i).trans hSmall
  exact actualHalfChainRowsBound _ _ (1/2) (Real.sqrt B*S) (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hS)
    (halfWeight_nonneg d η E) (halfWeight_nonneg d η A) hEr' hAr.1
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioPhysicalHalfChain432
