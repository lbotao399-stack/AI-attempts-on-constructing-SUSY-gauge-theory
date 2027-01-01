import ActualOldNativeGramUpperFromWeightedUnified432
import ActualOldNativeWindowResidualSmallness432
import ActualOldNativeRatioResidualFromPhysicalGap432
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
open Matrix XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPrincipalPathPower851 XuGap.ActualPhysicalWindowDecay851
  XuGap.ActualResolventExponential851 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851
open scoped Matrix BigOperators
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L

variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local instance : DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree):=Classical.decEq _
variable (A:XuGap.Sprint19.Rows (ActualOldOrdinaryNativeCol432 N) R)
local notation "w" => actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "G" => fullSelectedGram w A
theorem actualOldNativeCanonicalRatioResidualFromWeightedFloor432
    (hLfit:0<L)(hNM:N.val=L*M.val)(m ρ B:ℝ)
    (hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)
    (hr:Classical.choose (actualOldNativeCanonicalCovarianceLargeWindowRadius432 L m ρ B hm hm1 hρ hB)≤r)
    (hL:(G-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (haR:∀i,∑j,weightAbs d ρ G i j≤B)
    (haC:∀j,∑i,weightAbs d ρ G i j≤B):
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    rowCap (G*actualSymCovariance G O-1) (1/2:ℝ)∧
      colCap (G*actualSymCovariance G O-1) (1/2:ℝ):=by
  have hs:=Classical.choose_spec (actualOldNativeCanonicalCovarianceLargeWindowRadius432 L m ρ B hm hm1 hρ hB)
  have hM:m<B+2:=by linarith
  have hU:=actualOldNativeGramUpperFromWeighted432 N M L sites r tree A ρ B hρ.le haR haC
  have h:=actualOldNativeRatioResidualFromPhysicalGap432 N M L hLfit hNM sites r
    (hs.1.trans hr) tree A m (B+2) ρ B hm hM hρ hB hL hU haR haC (hs.2 r hr)
  have hPrice:B/(2*(B+2))≤(1/2:ℝ):=by
    apply (div_le_iff₀ (by positivity:0<2*(B+2))).mpr
    linarith
  exact ⟨fun i=>(h.1 i).trans hPrice,fun j=>(h.2 j).trans hPrice⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioResidualFromWeightedFloor432
