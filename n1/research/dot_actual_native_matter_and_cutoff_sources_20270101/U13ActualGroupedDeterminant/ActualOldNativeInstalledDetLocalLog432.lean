import ActualOldNativeHeldTreeOneUnified432
import ActualOldNativeSelectedGramBindingUnified432
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Literal §11.4 local log factor with same midpoint windows
and full selected identity-completed Gram. Original
actualFirstWindowPairedLocalLog432 is the negative-log F,
so owner exponent detLog is -F, summed over all three colors at
one physical link. Flat Gram is the original same-tag empty-sector
reference, supplied as that actual matrix. No new fitted matrix. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set XuGap.Sprint19
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualGeneratedAffineMask851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col" => Link N.val×Fin 3

def actualOldNativeDetWindowPatch432(L:ℕ)(r:ℝ)(q:Col):Finset Col:=
  actualOldOrdinaryMidpointWindow432 N (actualOldOrdinaryWindowRadius432 L r) q.1
theorem actualOldNativeDetWindowCenter432(L:ℕ)(r:ℝ)(q:Col):
    q∈actualOldNativeDetWindowPatch432 L r q:=by
  simp [actualOldNativeDetWindowPatch432,actualOldOrdinaryMidpointWindow432,nativeSupSelf]

def actualOldNativeDetWindowResolventDiag432(L:ℕ)(r:ℝ)
    (A:Matrix Col Col ℝ)(u:ℝ)(q:Col):ℝ:=by
  classical
  let P:=actualOldNativeDetWindowPatch432 L r q
  let q0:P:=⟨q,actualOldNativeDetWindowCenter432 L r q⟩
  exact (((A+u•(1:Matrix Col Col ℝ)).submatrix (fun x:P=>x.val) (fun x:P=>x.val))⁻¹) q0 q0

def actualOldNativeDetLocalPairNegativeLog432(L:ℕ)(r:ℝ)(A Aflat:Matrix Col Col ℝ)(e:Link N.val):ℝ:=
  ∑c:Fin 3,(1/2:ℝ)*∫u in Ioi (0:ℝ),
    actualOldNativeDetWindowResolventDiag432 L r Aflat u (e,c)-
    actualOldNativeDetWindowResolventDiag432 L r A u (e,c)

variable {Seed R:Type}[Fintype Seed][Fintype R]
/-- Use exact selected full Gram from the original canonical held
window roster. Aflat is supplied same-tag empty-sector full Gram. -/
def actualOldNativeInstalledDetLocalExponent432
    (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (A:XuGap.Sprint19.Rows Col R)(Aflat:Matrix Col Col ℝ)(e:Link N.val):ℂ:=
  -(actualOldNativeDetLocalPairNegativeLog432 L r
      (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) Aflat e:ℂ)

theorem actualOldNativeInstalledDetLocalExponentFlatZero432
    (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (A:XuGap.Sprint19.Rows Col R)(e:Link N.val):
    actualOldNativeInstalledDetLocalExponent432 L sites r tree A
      (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) e=0:=by
  simp [actualOldNativeInstalledDetLocalExponent432,actualOldNativeDetLocalPairNegativeLog432]

theorem actualOldNativeInstalledDetLocalExponentPairSum432
    (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (A:XuGap.Sprint19.Rows Col R)(Aflat:Matrix Col Col ℝ):
    ∑e:Link N.val,actualOldNativeInstalledDetLocalExponent432 L sites r tree A Aflat e=
    -(∑q:Col,((1/2:ℝ)*∫u in Ioi (0:ℝ),
      actualOldNativeDetWindowResolventDiag432 L r Aflat u q-
      actualOldNativeDetWindowResolventDiag432 L r
        (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) u q):ℂ):=by
  simp [actualOldNativeInstalledDetLocalExponent432,actualOldNativeDetLocalPairNegativeLog432,
    Fintype.sum_prod_type,Finset.sum_neg_distrib]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowCenter432
#print axioms Step17Source.Occupied.Marked.actualOldNativeInstalledDetLocalExponentFlatZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeInstalledDetLocalExponentPairSum432
