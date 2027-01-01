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

theorem actualOldNativeDetTailActualSignedGrade432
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

    (other:Matrix Col Col ℝ)(ref:Bool)(i:Col):
    let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
    let G:=fullSelectedGram w A
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let σ:=min (ρ/2) (γ/4)
    let KE:=Real.exp (-σ*(r/25))*B*KR
    KE/M0<1 →
    (∑'k:ℕ,∑x:Col,∑p:Fin k→Col,
      actualFirstPhysicalDeterminantNegativeLog432 (if ref then other else G)
        (if ref then G else other) O O (.windowTail ref i x k p))=
       (if ref then (1/2:ℝ) else -(1/2:ℝ))*
         (∫u in Set.Ioi (0:ℝ),((G+u•(1:Matrix Col Col ℝ))⁻¹-actualRtilde G O u) i i):=by
  classical
  let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
  let G:=fullSelectedGram w A
  let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
  let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
  let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
  let σ:=min (ρ/2) (γ/4)
  let KE:=Real.exp (-σ*(r/25))*B*KR
  dsimp only
  intro hSmall
  have hW(k:ℕ):∀x:Col,∀p:Fin k→Col,IntegrableOn (fun u:ℝ=>actualFirstWindowResolventWord432 G O u i x k p) (Ioi 0):=
    fun x p=>(actualOldNativeDetTailActualWindowIntegralPrice432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hM hρ hB hL hUorig haR haC i x k p).1
  have hgrade(k:ℕ):
    (∑x:Col,∑p:Fin k→Col,actualFirstPhysicalDeterminantNegativeLog432 (if ref then other else G)
      (if ref then G else other) O O (.windowTail ref i x k p))=
      (if ref then (1/2:ℝ) else -(1/2:ℝ))*
      (∫u in Ioi (0:ℝ),(-1:ℝ)^(k+1)*(actualRtilde G O u*(actualDefect G O u)^(k+1)) i i):=by
    cases ref
    · simpa using actualOldNativeDetWindowSignedGrade432 G other O O false i k (by simpa using hW k)
    · simpa using actualOldNativeDetWindowSignedGrade432 other G O O true i k (by simpa using hW k)
  change (∑'k:ℕ,∑x:Col,∑p:Fin k→Col,
      actualFirstPhysicalDeterminantNegativeLog432 (if ref then other else G)
        (if ref then G else other) O O (.windowTail ref i x k p))=
      (if ref then (1/2:ℝ) else -(1/2:ℝ))*
        (∫u in Ioi (0:ℝ),((G+u•(1:Matrix Col Col ℝ))⁻¹-actualRtilde G O u) i i)
  have heq:(fun k:ℕ=>∑x:Col,∑p:Fin k→Col,
      actualFirstPhysicalDeterminantNegativeLog432 (if ref then other else G)
        (if ref then G else other) O O (.windowTail ref i x k p))=
      (fun k:ℕ=>(if ref then (1/2:ℝ) else -(1/2:ℝ))*
        (∫u in Ioi (0:ℝ),(-1:ℝ)^(k+1)*(actualRtilde G O u*(actualDefect G O u)^(k+1)) i i)):=funext hgrade
  rw [heq,tsum_mul_left]
  rw [actualOldNativeDetTailActualSignedIntegral432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hM hρ hB hL hUorig haR haC i hSmall]
end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailActualSignedGrade432
