import ActualOldNativeDetActualDegreeReadHit432
import ActualOldNativeDetPhysicalDegreeCoverPrice432
import ActualOldNativeDetTailActualHalfSummable432
import ActualOldNativeCovarianceTailActualHalfSummable432
import ActualOldNativeGaussianPhysicalCounts432
import ActualOldNativeGaussianInactiveDet432
import ActualOldNativeDetActualSelectedRecombination432
import ActualOldNativeDetFullPhysicalCovariancePositive432
import ActualOldNativeGaussianDetFactor432
import Mathlib.Analysis.Matrix.PosDef
import ActualOldNativeDetSignedRecombination432
import ActualOldNativeDetTailActualDifferenceL1432
import ActualOldNativeDetTailActualSignedGrade432
import ActualOldNativeCovarianceTailActualSignedLog432
import ActualOldNativeDetTailActualSignedIntegral432
import ActualOldNativeDetWindowSignedGrade432
import ActualOldNativeDetTailActualWindowIntegralPrice432
import ActualOldNativeDetShiftedSignedIntegral432
import ActualOldNativeDetWeightedRowNorm432
import ActualOldNativeInverseAndOwnWindowCapsUnified432
import ActualOldNativeMidpointParentBoundUnified432
import ActualOldReversePhysicalAllWindowsUnified432
import ActualOldNativeSelectedCovarianceUnified432
import ActualOldNativeDetTailWeightedFromPhysicalGap432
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
  XuGap.ActualResolventExponential851
open MeasureTheory Set
open XuGap.ActualNativeInverseShell851
open scoped BigOperators Matrix Matrix.Norms.Operator
variable (N M:ℕ+)(L:ℕ)
local instance b1DetDegreePhysicalN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1DetDegreePhysicalM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1DetDegreePhysicalMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
variable {Seed R:Type}[Fintype Seed][Fintype R]
local instance b1DetDegreePhysicalAct (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool) :
    DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree) := Classical.decEq _

theorem actualOldNativeDetActualSelectedDegreeReadHit432
    (hLfit:0<L)(hNM:N.val=L*M.val)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(hr:200≤r)
    (tree:Link N.val→Bool)(A:Rows Col R)(m M0 ρ B:ℝ)
    (hm:0<m)(hM:m<M0)(hρ:0<ρ)(hB:0≤B)
    (hL:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-
      m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hUorig:(M0•(1:Matrix Col Col ℝ)-
      fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A).PosSemidef)
    (haR:∀i,∑j,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)
    (haC:∀j,∑i,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)


    (Aflat:Rows Col R)
    (hLf:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat-
      m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hUf:(M0•(1:Matrix Col Col ℝ)-
      fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat).PosSemidef)
    (haRf:∀i,∑j,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat) i j≤B)
    (haCf:∀j,∑i,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat) i j≤B)
    (hSmall:
      let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
      let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
      let σ:=min (ρ/2) (γ/4)
      K*(Real.exp (-σ*(r/25))*(B*K))≤1/(2*M0))
    (k:ℕ)(p:Col):
    let G:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A
    let Gflat:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let K:=M0⁻¹*KR
    let σ:=min (ρ/2) (γ/4)
    let ε:=Real.exp (-σ*(r/25))*(B*K)
    let KE:=Real.exp (-σ*(r/25))*B*KR
    let Sh:=Real.exp ((σ/4)*(L:ℝ)/(L:ℝ))*nativeShellConstant ((σ/4)/(L:ℝ))
    (∀ref:Bool,(∑i:Col,∑x:Col,∑w:Fin k→Col,if p∈actualFirstPhysicalDeterminantReads432 (.windowTail ref i x k w) then
      Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.windowTail ref i x k w)| else 0)≤
      Sh*(Real.sqrt (KR*KE/M0)*Sh*(Real.sqrt (KE/M0)*Sh)^k))∧
    (∑i:Col,∑w:Fin k→Col,if p∈actualFirstPhysicalDeterminantReads432 (.covarianceTail i k w) then
      Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.covarianceTail i k w)| else 0)≤
      Sh*(Real.sqrt (B*(K*ε))*(Real.sqrt (B*(K*ε))*Sh)^k):=by
  classical
  intro G Gflat O γ KR K σ ε KE Sh
  have hMp:=hm.trans hM
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hσ:0<σ:=lt_min (by positivity) (by positivity)
  have hd:∀i j:Col,0≤d i j:=fun _ _=>dist_nonneg
  have hzero:∀i:Col,d i i=0:=fun i=>dist_self _
  have htri:∀i j k:Col,d i j≤d i k+d k j:=fun _ _ _=>dist_triangle _ _ _
  have hShell(q:Col):∑i:Col,Real.exp (-(σ/4)*d i q)≤Sh:=by
    have hh:=actualOldNativeColumnShell432 N M L hLfit hNM (σ/4) (by linarith) q
    calc
      _=∑i:Col,Real.exp (-(σ/4)*d q i):=by
        apply Finset.sum_congr rfl;intro i _;rw [show d i q=d q i from dist_comm _ _]
      _≤_:=hh
  have hWindow(ref:Bool)(i:Col):∑x:Col,∑w:Fin k→Col,
      Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.windowTail ref i x k w)| *
      Real.exp (σ/4*(d i x+actualOldNativeDetWordDistance432 d x i k w))≤
        Real.sqrt (KR*KE/M0)*Sh*(Real.sqrt (KE/M0)*Sh)^k:=by
    cases ref
    · simpa only [Bool.false_eq_true,if_false] using actualOldNativeDetTailActualHalfCoefficient432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hM hρ hB hL hUorig haR haC Gflat false i k
    · simpa only [if_pos rfl,if_true] using actualOldNativeDetTailActualHalfCoefficient432 N M L hLfit hNM (fun x:Empty=>Empty.elim x) r hr tree Aflat m M0 ρ B hm hM hρ hB hLf hUf haRf haCf G true i k
  have hCov(i:Col):∑w:Fin k→Col,
      Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.covarianceTail i k w)| *
      Real.exp (σ/4*actualOldNativeDetWordDistance432 d i i k w)≤
      Real.sqrt (B*(K*ε))*(Real.sqrt (B*(K*ε))*Sh)^k:=by
    simpa only [K,KR,mul_assoc] using actualOldNativeCovarianceTailActualHalfShell432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hM hρ hB hL hUorig haR haC hSmall Gflat O i k
  constructor
  · intro ref
    have hCw:0≤Real.sqrt (KR*KE/M0)*Sh*(Real.sqrt (KE/M0)*Sh)^k:=
      (Finset.sum_nonneg (fun x _=>Finset.sum_nonneg (fun w _=>mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)))).trans (hWindow ref p)
    have hhit:=actualOldNativeDetWindowDegreeReadHit432 G Gflat O O d hd hzero htri (σ/4) _ Sh (by positivity) hCw ref k (hWindow ref) hShell p
    convert hhit using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro w _
    by_cases hp:p∈actualFirstPhysicalDeterminantReads432 (.windowTail ref i x k w) <;> simp [hp]
  · have hCc:0≤Real.sqrt (B*(K*ε))*(Real.sqrt (B*(K*ε))*Sh)^k:=
      (Finset.sum_nonneg (fun w _=>mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))).trans (hCov p)
    have hhit:=actualOldNativeDetCovDegreeReadHit432 G Gflat O O d hd hzero htri (σ/4) _ Sh (by positivity) hCc k hCov hShell p
    convert hhit using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro w _
    by_cases hp:p∈actualFirstPhysicalDeterminantReads432 (.covarianceTail i k w) <;> simp [hp]
end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetActualSelectedDegreeReadHit432
