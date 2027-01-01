import ActualOldNativeCanonicalCovarianceLargeWindow432
import ActualOldNativeSelectedGramFromMixedPhysicalRowsUnified432

/-! The actual original mixed positive/negative fine and noise row bank
supplies the actual full weighted Gram ceiling. The same genuine
selected Gram lower bound, with the original window chosen sufficiently
large independently of the physical torus, gives the physical C and Q.
No independent abstract row/column weights of the Gram or own-window
inverse callback is added. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSelectedGramWindowBinding851
open scoped Matrix BigOperators
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local instance : DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree):=Classical.decEq _
local notation "w"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

theorem actualOldNativeCanonicalCovarianceFromMixedRows432
    (A:Rows Col R)(rowAnchor:R→NativeSite M.val)
    (hLfit:0<L)(hNM:N.val=L*M.val)(m ρ B y:ℝ)
    (hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)(hy:0<y)
    (hr:Classical.choose (actualOldNativeCanonicalCovarianceLargeWindowRadius432 L m ρ (B^2+1) hm hm1 hρ (by positivity))≤r)
    (hL:(fullSelectedGram w A-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hRow:∀a,∑q:Col,|A.L a q| *Real.exp (ρ*actualOldNativeMixedPhysicalRowDist432 N M L rowAnchor a q)≤B)
    (hCol:∀q,∑a:R,|A.L a q| *Real.exp (ρ*actualOldNativeMixedPhysicalRowDist432 N M L rowAnchor a q)≤B):
    let C:=(w).cov A
    let Q:=y⁻¹•C⁻¹
    C.PosDef ∧ Q.PosDef ∧ (y•Q)*C=1:=by
  have hG:=actualOldNativeSelectedGramFromMixedPhysicalRows432 N M L sites r tree A rowAnchor ρ B hρ.le hB hRow hCol
  exact actualOldNativeCanonicalCovarianceFromWeightedFloor432 N M L sites r tree A hLfit hNM m ρ (B^2+1) y hm hm1 hρ (by positivity) hy hr hL hG.1 hG.2
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalCovarianceFromMixedRows432
