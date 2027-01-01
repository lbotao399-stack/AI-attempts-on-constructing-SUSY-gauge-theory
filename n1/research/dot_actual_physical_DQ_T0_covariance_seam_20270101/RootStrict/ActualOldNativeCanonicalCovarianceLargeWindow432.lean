import ActualOldNativeGramUpperFromWeightedUnified432
import ActualOldNativeWindowResidualSmallness432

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
  XuGap.ActualResolventExponential851
open scoped Matrix BigOperators
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L

theorem actualOldNativeCanonicalCovarianceLargeWindowRadius432
    (m ρ B:ℝ)(hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B):
    ∃r0:ℝ,200≤r0 ∧ ∀r:ℝ,r0≤r→
      let M0:=B+2
      let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
      let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
      let σ:=min (ρ/2) (γ/4)
      K*(Real.exp (-σ*(r/25))*(B*K))≤1/(2*M0):=by
  let M0:=B+2
  have hMp:0<M0:=by dsimp [M0];linarith
  have hM:m<M0:=by dsimp [M0];linarith
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
  let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  exact actualOldNativeWindowResidualEventuallySmall432 M0 ρ γ B K hMp hρ hγ hB

variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local instance : DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree):=Classical.decEq _
variable (A:XuGap.Sprint19.Rows (ActualOldOrdinaryNativeCol432 N) R)
local notation "w" => actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "G" => fullSelectedGram w A
theorem actualOldNativeCanonicalCovarianceFromWeightedFloor432
    (hLfit:0<L)(hNM:N.val=L*M.val)(m ρ B y:ℝ)
    (hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)(hy:0<y)
    (hr:Classical.choose (actualOldNativeCanonicalCovarianceLargeWindowRadius432 L m ρ B hm hm1 hρ hB)≤r)
    (hL:(G-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (haR:∀i,∑j,weightAbs d ρ G i j≤B)
    (haC:∀j,∑i,weightAbs d ρ G i j≤B):
    let C:=(w).cov A
    let Q:=y⁻¹•C⁻¹
    C.PosDef ∧ Q.PosDef ∧ (y•Q)*C=1:=by
  have hs:=Classical.choose_spec (actualOldNativeCanonicalCovarianceLargeWindowRadius432 L m ρ B hm hm1 hρ hB)
  have hM:m<B+2:=by linarith
  have hU:=actualOldNativeGramUpperFromWeighted432 N M L sites r tree A ρ B hρ.le haR haC
  exact actualOldGlobalNativeCovarianceFromPhysicalGap432 N M L hLfit hNM sites r
    (hs.1.trans hr) tree A m (B+2) ρ B y hm hM hρ hB hy hL hU haR haC (hs.2 r hr)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalCovarianceLargeWindowRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalCovarianceFromWeightedFloor432
