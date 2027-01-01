import ActualOldNativeGaussianSelectedCovDetGeneric432
import ActualOldReversePhysicalAllWindowsUnified432
import Mathlib.LinearAlgebra.Matrix.Block
/-! Determinant of original active Gaussian covariance equals full
identity-completed covariance determinant on the same physical
selected windows. No determinant of a precision marginal. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualFiniteSU2OverlapU01
 XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable (N M:ℕ+)(L:ℕ)
local instance b1GaussianInactiveDetN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1GaussianInactiveDetM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1GaussianInactiveDetMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (A:Rows (Link N.val×Fin 3) R)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "Gram"=>fullSelectedGram Win A
local instance b1GaussianInactiveDetActive : DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree):=Classical.decEq _
local notation "O"=>actualOldReversePhysicalAllWindows432 (N:=N) L r
theorem actualOldNativeFullGaussianCovDet432(hG:(Gram).PosDef):
    (actualSymCovariance Gram O).det=((Win).cov A).det:=by
  exact actualOldNativeSelectedCovDetGeneric432 Win A O hG (fun _=>rfl)
    (Equiv.refl _) (fun _=>rfl)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFullGaussianCovDet432
