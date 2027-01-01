import ActualOldReversePhysicalAllWindowsCore432
import ActualFirstWindowDeterminantNumericalRole432

/-! Literal actual original OLD determinant localPair specialization:
the true selected B7 full Gram and the exact U13 all-physical old
midpoint windows. One physical raw link and its complete color
trace; no extra normalization, no newly fitted covariance. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]
local notation "Col"=>ActualOldOrdinaryNativeCol432 N

theorem actualOldPhysicalDeterminantLocalPair_sum432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (A:Rows Col R)(Aflat:Matrix Col Col ℝ):
    let G:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    (∑e:Link N.val,actualFirstPhysicalDeterminantNegativeLog432 G Aflat O O (.localPair e)) =
      ∑i:Col,actualFirstWindowPairedLocalLog432 G Aflat O O i:=by
  exact actualFirstPhysicalLocalPair_sum432 _ _ _ _

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalDeterminantLocalPair_sum432
