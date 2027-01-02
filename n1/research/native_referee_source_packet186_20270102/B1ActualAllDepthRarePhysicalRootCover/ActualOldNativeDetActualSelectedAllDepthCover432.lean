import ActualOldNativeDetAllDepthCoverFromDegreeHit432
import ActualOldNativeDetActualSelectedDegreeReadHit432
import ActualOldNativeDetOriginalTailDegreeCover432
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
local instance b1DetDepthPhysicalN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1DetDepthPhysicalM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1DetDepthPhysicalMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
variable {Seed R:Type}[Fintype Seed][Fintype R]
local instance b1DetDepthPhysicalAct (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool) :
    DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree) := Classical.decEq _

theorem actualOldNativeDetActualSelectedAllDepthCover432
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
    (α:ℝ)(hα:0≤α)(b:ℕ)(root:NativeSite M.val):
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
    let W0:=Real.sqrt (KR*KE/M0)*Sh
    let δW:=Real.sqrt (KE/M0)*Sh
    let C0:=Real.sqrt (B*(K*ε))
    let δC:=C0*Sh
    let J0:=(((2*b+1)^4*(12*L^4):ℕ):ℝ)*Sh
    let F:=fun l:ActualFirstPhysicalDeterminantLabel432 (Link N.val)=>
      if root∈actualOldNativeDetReadSiteSupport432 N M L b l then
        Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O l| *
        Real.exp (α*(actualOldNativeDetReadCenterSet432 N M L l).card) else 0
    δW*Real.exp α≤1/2→δC*Real.exp α≤1/2→
    Summable (fun l:ActualOldNativeDetOriginalTailLabel432 (Link N.val)=>F l.val)∧
    (∑'l:ActualOldNativeDetOriginalTailLabel432 (Link N.val),F l.val)≤
      4*J0*W0*Real.exp (3*α)+2*J0*C0*Real.exp (2*α):=by
  classical
  intro G Gflat O γ KR K σ ε KE Sh W0 δW C0 δC J0 F hWsmall hCsmall
  have hMp:=hm.trans hM
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hσ:0<σ:=lt_min (by positivity) (by positivity)
  let p0:Col:=Classical.choice inferInstance
  have hSh:0≤Sh:=(Finset.sum_nonneg (fun i _=>Real.exp_nonneg _)).trans
    (actualOldNativeColumnShell432 N M L hLfit hNM (σ/4) (by linarith) p0)
  have hW0:0≤W0:=mul_nonneg (Real.sqrt_nonneg _) hSh
  have hδW:0≤δW:=mul_nonneg (Real.sqrt_nonneg _) hSh
  have hC0:0≤C0:=Real.sqrt_nonneg _
  have hδC:0≤δC:=mul_nonneg hC0 hSh
  have hJ0:0≤J0:=mul_nonneg (Nat.cast_nonneg _) hSh
  have hf(l:ActualFirstPhysicalDeterminantLabel432 (Link N.val)):0≤F l:=by unfold F;split <;> positivity
  have hRead(k:ℕ)(p:Col):=actualOldNativeDetActualSelectedDegreeReadHit432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hM hρ hB hL hUorig haR haC
    Aflat hLf hUf haRf haCf hSmall k p
  exact actualOldNativeDetAllDepthCoverFromDegreeHit432 N M L hLfit hNM G Gflat O Sh W0 δW C0 δC α hSh hW0 hδW hC0 hδC hα hWsmall hCsmall
    (fun ref k p=>(hRead k p).1 ref) (fun k p=>(hRead k p).2) b root
end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetActualSelectedAllDepthCover432
