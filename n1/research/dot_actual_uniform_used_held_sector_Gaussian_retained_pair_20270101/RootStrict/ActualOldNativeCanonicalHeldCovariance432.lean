import ActualOldNativeCanonicalUsedHeldGaussianSectorMass432
import ActualOldNativeSelectedCovarianceUnified432

/-! Exact original actual midpoint Windows and identity-completed
full selected Gram on one canonical held state. The global physical
window roster has the same geometric patch at each actual active
coordinate, including all inactive columns inside that patch.
The original full Gram floor/ceiling and row/column residual
estimates imply the literal selected C=w.cov A is positive,
and hence its true used-coordinate comparison Gaussian is normalized.
No new independently chosen local precision. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedCovarianceDerived851 XuGap.ActualRowColQuadratic851
open Matrix
open scoped Matrix BigOperators
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed RowIndex:Type}[Fintype Seed][Fintype RowIndex]

def actualOldNativeCanonicalWindowRoster432(r:ℝ):NativeWindowRoster (ActualOldOrdinaryNativeCol432 N) where
  patch q:=actualOldOrdinaryMidpointWindow432 N (actualOldOrdinaryWindowRadius432 L r) q.1
  center q:=by simp [actualOldOrdinaryMidpointWindow432,nativeSupSelf]

variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (A:XuGap.Sprint19.Rows (ActualOldOrdinaryNativeCol432 N) RowIndex)
local instance : DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree):=Classical.decEq _
local notation "w" => actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "G" => fullSelectedGram w A
local notation "O" => actualOldNativeCanonicalWindowRoster432 N L r
theorem actualOldNativeCanonicalSelectedCovariance432
    (m Mx K ε y:ℝ)(hm:0<m)(hM:m<Mx)(hK:0≤K)(hε:0≤ε)(hy:0<y)
    (hL:(G-m•(1:Matrix (ActualOldOrdinaryNativeCol432 N) (ActualOldOrdinaryNativeCol432 N) ℝ)).PosSemidef)
    (hU:(Mx•(1:Matrix (ActualOldOrdinaryNativeCol432 N) (ActualOldOrdinaryNativeCol432 N) ℝ)-G).PosSemidef)
    (hR:rowCap G⁻¹ K)(hC:colCap G⁻¹ K)
    (hER:rowCap (actualDefect G O 0) ε)(hEC:colCap (actualDefect G O 0) ε)
    (hsmall:K*ε≤1/(2*Mx)):
    let C:=(w).cov A
    let Q:=y⁻¹•C⁻¹
    C.PosDef ∧ Q.PosDef ∧ (y•Q)*C=1 ∧
      ((K+K*ε)•(1:Matrix (ActualOldOrdinaryActiveCol432 N M L sites r tree)
        (ActualOldOrdinaryActiveCol432 N M L sites r tree) ℝ)-C).PosSemidef:=by
  classical
  exact actualOriginalCovarianceDerived w A O (by intro i; rfl) m Mx K ε y
    hm hM hK hε hy hL hU hR hC hER hEC hsmall

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalSelectedCovariance432
