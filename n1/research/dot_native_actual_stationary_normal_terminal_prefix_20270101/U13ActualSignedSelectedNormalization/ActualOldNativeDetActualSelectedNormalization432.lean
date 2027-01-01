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
open scoped BigOperators Matrix Matrix.Norms.Operator
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
variable {Seed R:Type}[Fintype Seed][Fintype R]
local instance (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool) :
    DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree) := Classical.decEq _

theorem actualOldNativeDetActualSelectedNormalization432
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
    (sg:ℝ)(hsg:0<sg):
    let G:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A
    let Gflat:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let K:=M0⁻¹*KR
    let σ:=min (ρ/2) (γ/4)
    let ε:=Real.exp (-σ*(r/25))*(B*K)
    let KE:=Real.exp (-σ*(r/25))*B*KR
    KE/M0<1→B*(K*ε)<1→
    let F:ℝ:=(∑e:Link N.val,actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.localPair e))+
      (∑i:Col,∑'k:ℕ,∑x:Col,∑p:Fin k→Col,actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.windowTail false i x k p))+
      (∑i:Col,∑'k:ℕ,∑x:Col,∑p:Fin k→Col,actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.windowTail true i x k p))+
      (∑'k:ℕ,∑i:Col,∑p:Fin k→Col,actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.covarianceTail i k p))
    let nActive:=(actualOldNativeActiveLinks432 N M L sites r tree).card
    let nFrozen:=(actualOldNativeFrozenLinks432 N M L sites r tree).card
    let nNonTree:=(actualOldNativeNonTreeLinks432 N tree).card
    sg^nActive*Real.sqrt ((actualOldOrdinaryNativeWindows432 N M L sites r tree).cov A).det=
      (sg^nNonTree*(Real.sqrt Gflat.det)⁻¹)*(sg^nFrozen)⁻¹*Real.exp (-F):=by
  classical
  let sites0:Empty→Finset (NativeSite M.val):=Empty.elim
  let G:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A
  let Gflat:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites0 r tree) Aflat
  let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
  dsimp only
  intro hKE hEc
  have hF:=actualOldNativeDetActualSelectedRecombination432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hM hρ hB hL hUorig haR haC
    Aflat hLf hUf haRf haCf hSmall hKE hEc
  let nActive:=(actualOldNativeActiveLinks432 N M L sites r tree).card
  let nFrozen:=(actualOldNativeFrozenLinks432 N M L sites r tree).card
  let nNonTree:=(actualOldNativeNonTreeLinks432 N tree).card
  have hn:nNonTree=nActive+nFrozen:=actualOldNativePhysicalLinkCounts432 N M L sites r tree
  have hGp:G.PosDef:=actualPositiveFromFloor G m hm hL
  have hGpd:0<G.det:=hGp.det_pos
  have hFpd:0<Gflat.det:=(actualPositiveFromFloor Gflat m hm hLf).det_pos
  have hCpd:0<(actualSymCovariance G O).det:=(actualOldNativeDetFullPhysicalCovariancePositive432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hM hρ hB hL hUorig haR haC hSmall).det_pos
  have hh:=actualOldNativeGaussianDetFactor432 G (actualSymCovariance G O) Gflat hGpd hCpd hFpd sg hsg nActive nFrozen nNonTree hn
  dsimp only at hh
  rw [show (1+(G*actualSymCovariance G O-1):Matrix Col Col ℝ)=G*actualSymCovariance G O by abel] at hh
  -- The true original coefficient total is a negative logarithm.
  rw [←actualOldNativeFullGaussianCovDet432 N M L sites r tree A hGp,hF]
  change sg^nActive*Real.sqrt (actualSymCovariance G O).det=
    (sg^nNonTree*(Real.sqrt Gflat.det)⁻¹)*(sg^nFrozen)⁻¹*
      Real.exp (-((1/2:ℝ)*(Real.log G.det-Real.log Gflat.det-Real.log ((G*actualSymCovariance G O).det))))
  rw [show -((1/2:ℝ)*(Real.log G.det-Real.log Gflat.det-Real.log ((G*actualSymCovariance G O).det)))=
    -(Real.log G.det-Real.log Gflat.det)/2+Real.log ((G*actualSymCovariance G O).det)/2 by ring]
  exact hh
end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetActualSelectedNormalization432
