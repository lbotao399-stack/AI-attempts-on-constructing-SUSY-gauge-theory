import OriginalActualExteriorCoefficientRead851
import OriginalActualWickLiteralPathExpansion851
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic

/-! Continuity of one actual fixed original ordered physical exterior
coefficient in its finite numerical open and contraction tables.
No topology or operator-norm convergence on the whole physical
exterior space is assumed. This passes a uniform literal finite path
bound to the actual countable grouped path coefficient limit. -/
namespace XuGap.ActualWickTablePolynomial851
open ActualWickOrderedRecords851 ActualWickLiteralPathExpansion851 ActualExteriorCoefficientRead851
noncomputable section
variable {S Out T:Type*}[DecidableEq S][LinearOrder Out][TopologicalSpace T]

def actualTableRead (outList:S→List Out)(a:S→Out→ℂ)(c:S→S→ℂ)(w:List S)(target:Finset Out):ℂ:=
  actualOutputCoefficient target
    (actualOpenTransfer (actualOpenKernel outList a (fun _ q=>q) (signedBasis Out))
      (actualWickState (signedBasis S) (signedContraction S c) w))

def actualTableTerm (a:S→Out→ℂ)(q:List (S×Out))(target:Finset Out):ℂ:=
  actualOpenPathCoef a q*actualOutputCoefficient target
    (openProduct (signedBasis Out) (actualOpenPathWord (fun _ p=>p) q))

def actualRecordTablePolynomial (outList:S→List Out)(a:S→Out→ℂ)(c:S→S→ℂ)(t:WickRecord S)(target:Finset Out):ℂ:=
  t.sign*pairProduct c t.pairs *
    ((actualOpenPaths outList t.opens).map (fun q=>actualTableTerm a q target)).sum

omit [DecidableEq S] in
theorem actualRecordTableExact (outList:S→List Out)(a:S→Out→ℂ)(c:S→S→ℂ)
    (t:WickRecord S)(target:Finset Out):
    actualOutputCoefficient target
      (evaluateRecord (actualOpenKernel outList a (fun _ q=>q) (signedBasis Out)) c t)=
      actualRecordTablePolynomial outList a c t target:=by
  unfold evaluateRecord actualRecordTablePolynomial
  rw [←actualOpenPathSumExact outList a (fun _ q=>q) (signedBasis Out) t.opens,map_smul,map_list_sum,List.map_map]
  simp only [smul_eq_mul]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  simp [Function.comp_apply,openPathEval,actualTableTerm]

theorem actualTablePolynomialExact (outList:S→List Out)(a:S→Out→ℂ)(c:S→S→ℂ)(w:List S)(target:Finset Out):
    actualTableRead outList a c w target=
      ((actualWickRecords w).map (fun t=>actualRecordTablePolynomial outList a c t target)).sum:=by
  unfold actualTableRead
  rw [actualOccupiedOrderedWickOpen]
  unfold recordsValue
  rw [map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact actualRecordTableExact outList a c t target

omit [DecidableEq S] in
theorem actualRecordTableContinuous (outList:S→List Out)(a:T→S→Out→ℂ)(c:T→S→S→ℂ)
    (t:WickRecord S)(target:Finset Out)
    (ha:∀ i q,Continuous (fun x=>a x i q))(hc:∀ i j,Continuous (fun x=>c x i j)):
    Continuous (fun x=>actualRecordTablePolynomial outList (a x) (c x) t target):=by
  unfold actualRecordTablePolynomial
  have hp:Continuous (fun x=>pairProduct (c x) t.pairs):=by
    unfold pairProduct
    exact continuous_list_prod _ (fun p _=>hc p.1 p.2)
  have ho:Continuous (fun x=>((actualOpenPaths outList t.opens).map (fun q=>actualTableTerm (a x) q target)).sum):=by
    apply continuous_list_sum
    intro q _
    unfold actualTableTerm actualOpenPathCoef
    exact (continuous_list_prod _ (fun p _=>ha p.1 p.2)).mul continuous_const
  exact (continuous_const.mul hp).mul ho

theorem actualTableReadContinuous (outList:S→List Out)(a:T→S→Out→ℂ)(c:T→S→S→ℂ)(w:List S)(target:Finset Out)
    (ha:∀ i q,Continuous (fun x=>a x i q))(hc:∀ i j,Continuous (fun x=>c x i j)):
    Continuous (fun x=>actualTableRead outList (a x) (c x) w target):=by
  simp_rw [actualTablePolynomialExact]
  apply continuous_list_sum
  intro t _
  exact actualRecordTableContinuous outList a c t target ha hc

end
end XuGap.ActualWickTablePolynomial851
#print axioms XuGap.ActualWickTablePolynomial851.actualRecordTableExact
#print axioms XuGap.ActualWickTablePolynomial851.actualTablePolynomialExact
#print axioms XuGap.ActualWickTablePolynomial851.actualRecordTableContinuous
#print axioms XuGap.ActualWickTablePolynomial851.actualTableReadContinuous
