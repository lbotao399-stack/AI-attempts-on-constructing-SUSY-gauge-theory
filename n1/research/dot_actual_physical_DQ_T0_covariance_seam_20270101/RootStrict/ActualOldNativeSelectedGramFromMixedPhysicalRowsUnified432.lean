import Step05ActualSelectedWeightedGramFromMixedRowsUnified432
import ActualOldNativeGramUpperFromWeightedUnified432

/-! Original old full weighted Gram bound from the SAME actual
raw mixed row/column coefficient source. True physical coarse
row anchor supplied by actual signed row registration; active
column masking only decreases positive magnitude. Triangle is
literal native centered-parent metric. No dependence on affine
source/coarse predictor offset f. -/
namespace Step17Source.Occupied.Marked
open Matrix Step17Source.Occupied.HardTwo XuGap.Sprint19
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPrincipalPathPower851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

def actualOldNativeMixedPhysicalRowDist432(rowAnchor:R→NativeSite M.val)(a:R)(q:Col):ℝ:=
  dist (rowAnchor a) (nativeCenteredParent (m:=M.val) L q.1.1)

theorem actualOldNativeSelectedGramFromMixedPhysicalRows432
    (A:Rows Col R)(rowAnchor:R→NativeSite M.val)(ρ B:ℝ)(hρ:0≤ρ)(hB:0≤B)
    (hRow:∀a,∑q:Col,|A.L a q| *Real.exp (ρ*actualOldNativeMixedPhysicalRowDist432 N M L rowAnchor a q)≤B)
    (hCol:∀q,∑a:R,|A.L a q| *Real.exp (ρ*actualOldNativeMixedPhysicalRowDist432 N M L rowAnchor a q)≤B):
    (∀i,∑j,weightAbs (actualOldNativeColumnDist432 N M L) ρ (fullSelectedGram (Win) A) i j≤B^2+1)∧
    (∀j,∑i,weightAbs (actualOldNativeColumnDist432 N M L) ρ (fullSelectedGram (Win) A) i j≤B^2+1):=by
  classical
  let dr:=actualOldNativeMixedPhysicalRowDist432 N M L rowAnchor
  have htri:∀a i j,actualOldNativeColumnDist432 N M L i j≤dr a i+dr a j:=by
    intro a i j
    unfold actualOldNativeColumnDist432 dr actualOldNativeMixedPhysicalRowDist432
    rw [dist_comm (rowAnchor a) (nativeCenteredParent (m:=M.val) L i.1.1)]
    exact dist_triangle _ _ _
  have hp:∀a q,actualFirstMixedRowWeight432 Win A dr ρ a q≤
    |A.L a q| *Real.exp (ρ*dr a q):=by
    intro a q
    unfold actualFirstMixedRowWeight432 XuGap.Sprint19.Windows.coeff
    by_cases h:q∈(Win).active
    · simp [h]
    · simp [h,mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)]
  have hr:∀a,∑q:Col,actualFirstMixedRowWeight432 Win A dr ρ a q≤B:=
    fun a=>(Finset.sum_le_sum (fun q _=>hp a q)).trans (hRow a)
  have hc:∀q,∑a:R,actualFirstMixedRowWeight432 Win A dr ρ a q≤B:=
    fun q=>(Finset.sum_le_sum (fun a _=>hp a q)).trans (hCol q)
  exact actualFirstSelectedWeightedGramUpper432 Win A (actualOldNativeColumnDist432 N M L)
    dr ρ B hρ hB (fun i=>dist_self _) htri hr hc

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedGramFromMixedPhysicalRows432
