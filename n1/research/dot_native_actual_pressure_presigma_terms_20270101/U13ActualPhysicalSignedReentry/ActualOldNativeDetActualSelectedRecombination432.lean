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

theorem actualOldNativeDetActualSelectedRecombination432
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
      K*(Real.exp (-σ*(r/25))*(B*K))≤1/(2*M0)):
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
    (∑e:Link N.val,actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.localPair e))+
      (∑i:Col,∑'k:ℕ,∑x:Col,∑p:Fin k→Col,actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.windowTail false i x k p))+
      (∑i:Col,∑'k:ℕ,∑x:Col,∑p:Fin k→Col,actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.windowTail true i x k p))+
      (∑'k:ℕ,∑i:Col,∑p:Fin k→Col,actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.covarianceTail i k p))=
        (1/2:ℝ)*(Real.log G.det-Real.log Gflat.det-Real.log ((G*actualSymCovariance G O).det)):=by
  classical
  let sites0:Empty→Finset (NativeSite M.val):=Empty.elim
  let G:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A
  let Gflat:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites0 r tree) Aflat
  let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
  dsimp only
  intro hKE hEc
  apply actualOldNativeDetSignedRecombination432 G Gflat O O m hm hL hLf
  · intro i
    exact actualOldNativeDetTailActualDifferenceL1432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hM hρ hB hL hUorig haR haC i
  · intro i
    exact actualOldNativeDetTailActualDifferenceL1432 N M L hLfit hNM sites0 r hr tree Aflat m M0 ρ B hm hM hρ hB hLf hUf haRf haCf i
  · intro i
    exact actualOldNativeDetTailActualSignedGrade432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hM hρ hB hL hUorig haR haC Gflat false i hKE
  · intro i
    exact actualOldNativeDetTailActualSignedGrade432 N M L hLfit hNM sites0 r hr tree Aflat m M0 ρ B hm hM hρ hB hLf hUf haRf haCf G true i hKE
  · exact actualOldNativeCovarianceTailActualSignedLog432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hM hρ hB hL hUorig haR haC hSmall Gflat O (by
      simpa only [mul_assoc] using hEc)
end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetActualSelectedRecombination432
