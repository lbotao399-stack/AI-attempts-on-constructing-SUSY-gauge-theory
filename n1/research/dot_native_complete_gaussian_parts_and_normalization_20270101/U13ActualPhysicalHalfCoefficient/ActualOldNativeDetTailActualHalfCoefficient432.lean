import ActualOldNativeInverseAndOwnWindowCapsUnified432
import ActualOldNativeMidpointParentBoundUnified432
import ActualOldReversePhysicalAllWindowsUnified432
import ActualOldNativeSelectedCovarianceUnified432
import ActualOldNativeDetTailActualWindowIntegralPrice432
import ActualOldNativeDetTailCoefficientHalf432
import ActualOldNativeDetTailOrderedIntegralPrice432

/-! Exact ORIGINAL OLD native full covariance from actual selected
physical gap and weighted row capacities. Same B7 active windows,
U13 true full physical own-window roster, no independent inverse,
no hard2 geometry. Original active compression is after full Gram
with every boundary row retained. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPrincipalPathPower851 XuGap.ActualPhysicalWindowDecay851
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedCovarianceDerived851 XuGap.ActualRowColQuadratic851
  XuGap.ActualResolventExponential851 XuGap.ActualNativeInverseShell851
open MeasureTheory Set
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
variable {Seed R:Type}[Fintype Seed][Fintype R]
local instance (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool) :
    DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree) := Classical.decEq _

theorem actualOldNativeDetTailActualHalfCoefficient432
    (hLfit:0<L)(hNM:N.val=L*M.val)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(hr:200≤r)
    (tree:Link N.val→Bool)(A:Rows Col R)(m M0 ρ B:ℝ)
    (hm:0<m)(hM:m<M0)(hρ:0<ρ)(hB:0≤B)
    (hL:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-
      m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hU:(M0•(1:Matrix Col Col ℝ)-
      fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A).PosSemidef)
    (haR:∀i,∑j,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)
    (haC:∀j,∑i,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)

    (other:Matrix Col Col ℝ)(ref:Bool)(i:Col)(k:ℕ):
    let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
    let G:=fullSelectedGram w A
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let σ:=min (ρ/2) (γ/4)
    let KE:=Real.exp (-σ*(r/25))*B*KR
    let S:=Real.exp ((σ/4)*(L:ℝ)/(L:ℝ))*nativeShellConstant ((σ/4)/(L:ℝ))
    (∑x:Col,∑p:Fin k→Col,
      Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 (if ref then other else G)
        (if ref then G else other) O O (.windowTail ref i x k p)| *
      Real.exp (σ/4*(d i x+actualOldNativeDetWordDistance432 d x i k p)))≤
        Real.sqrt (KR*KE/M0)*S*(Real.sqrt (KE/M0)*S)^k:=by
  classical
  let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
  let G:=fullSelectedGram w A
  let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
  let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
  let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
  let σ:=min (ρ/2) (γ/4)
  let KE:=Real.exp (-σ*(r/25))*B*KR
  let S:=Real.exp ((σ/4)*(L:ℝ)/(L:ℝ))*nativeShellConstant ((σ/4)/(L:ℝ))
  have hMp:=hm.trans hM
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hσ:0<σ:=lt_min (by linarith) (by linarith)
  have hKR:0≤KR:=by
    have h0:=actualOldNativeDetTailWeightedFromPhysicalGap432 N M L hLfit hNM sites r hr tree A m M0 0 ρ B hm hM (by norm_num) hρ hB hL hU haR haC
    have hh:0≤∑j:Col,weightAbs d σ (actualRtilde G O 0) i j:=
      Finset.sum_nonneg (fun j _=>weightAbsNonneg d σ _ i j)
    have hh':0≤M0⁻¹*KR:=by simpa [KR,γ,mul_assoc] using (hh.trans (h0.1.1 i))
    exact nonneg_of_mul_nonneg_right hh' (inv_pos.mpr hMp)
  have hKE:0≤KE:=by dsimp [KE];positivity
  have hShell:∀i:Col,∑j:Col,Real.exp (-(σ/4)*d i j)≤S:=fun i=>
    actualOldNativeColumnShell432 N M L hLfit hNM (σ/4) (by linarith) i
  have hS:0≤S:=(Finset.sum_nonneg (fun j _=>Real.exp_nonneg (-(σ/4)*d i j))).trans (hShell i)
  have hI:∀x:Col,∀p:Fin k→Col,|∫u in Set.Ioi (0:ℝ),actualFirstWindowResolventWord432 G O u i x k p|≤
    (KR*KE/M0)*(KE/M0)^k*Real.exp (-σ*(d i x+actualOldNativeDetWordDistance432 d x i k p)):=by
    intro x p
    exact (actualOldNativeDetTailActualWindowIntegralPrice432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hM hρ hB hL hU haR haC i x k p).2
  apply actualOldNativeDetTailCoefficientHalfShell432 (if ref then other else G) (if ref then G else other) O O ref d σ
    (KR*KE/M0) (KE/M0) S hσ.le (by positivity) (by positivity) hS (fun _ _=>dist_nonneg) hShell i k
  cases ref <;> simpa using hI

end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailActualHalfCoefficient432
