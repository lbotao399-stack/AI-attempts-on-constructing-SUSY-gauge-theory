import ActualComparisonCanonicalCARCore432

/-! Exact whole comparison region choices; retain list positions
and original CAR concatenation before exteriorization once. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open CliffordAlgebra
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
variable {F:Type*}[DecidableEq F]

theorem actualComparisonCARWord_append432 (a b:List (SignedSlot F)):
    actualComparisonCARWord (a++b)=actualComparisonCARWord a*actualComparisonCARWord b:=by
  induction a with
  | nil=>simp [actualComparisonCARWord]
  | cons i a ih=>
    simp [actualComparisonCARWord,ih,mul_assoc]

def actualComparisonTermJoin432 (a b:PhysicalComparisonTerm F):PhysicalComparisonTerm F:=
  (a.1*b.1,a.2++b.2)

def actualComparisonRegionChoices432 :
    List (List (PhysicalComparisonTerm F))→List (PhysicalComparisonTerm F)
  | []=>[(1,[])]
  | a::rest=>a.flatMap (fun x=>(actualComparisonRegionChoices432 rest).map
      (actualComparisonTermJoin432 x))

theorem actualComparisonRegionPolynomial_mapJoin432
    (x:PhysicalComparisonTerm F)(l:List (PhysicalComparisonTerm F)):
    actualComparisonRegionPolynomial (l.map (actualComparisonTermJoin432 x))=
    (x.1 • actualComparisonCARWord x.2)*actualComparisonRegionPolynomial l:=by
  induction l with
  | nil=>simp [actualComparisonRegionPolynomial]
  | cons a l ih=>
    simp only [List.map_cons,actualComparisonRegionPolynomial,List.sum_cons,
      actualComparisonTermJoin432,actualComparisonCARWord_append432]
    rw [←actualComparisonRegionPolynomial,ih,mul_add]
    rw [smul_mul_smul_comm]

theorem actualComparisonRegionPolynomial_flatJoin432
    (a b:List (PhysicalComparisonTerm F)):
    actualComparisonRegionPolynomial
      (a.flatMap fun x=>b.map (actualComparisonTermJoin432 x))=
    actualComparisonRegionPolynomial a*actualComparisonRegionPolynomial b:=by
  induction a with
  | nil=>simp [actualComparisonRegionPolynomial]
  | cons x a ih=>
    simp only [List.flatMap_cons,actualComparisonRegionPolynomial,List.map_append,
      List.sum_append,List.map_cons,List.sum_cons,add_mul]
    rw [←actualComparisonRegionPolynomial,actualComparisonRegionPolynomial_mapJoin432]
    rw [←actualComparisonRegionPolynomial,ih]

theorem actualComparisonRegionChoicesCAR432
    (regions:List (List (PhysicalComparisonTerm F))):
    actualComparisonRegionPolynomial (actualComparisonRegionChoices432 regions)=
      actualWholeComparisonCAR regions:=by
  induction regions with
  | nil=>simp [actualComparisonRegionChoices432,actualComparisonRegionPolynomial,
      actualWholeComparisonCAR,actualComparisonCARWord]
  | cons a r ih=>
    rw [actualComparisonRegionChoices432,actualComparisonRegionPolynomial_flatJoin432,ih]
    simp [actualWholeComparisonCAR]

theorem actualWholeComparisonSymbolChoices432
    (regions:List (List (PhysicalComparisonTerm F))):
    actualWholeComparisonSymbol regions=
      ((actualComparisonRegionChoices432 regions).map
        (fun t=>t.1 • actualComparisonCanonicalSymbol t.2)).sum:=by
  unfold actualWholeComparisonSymbol
  rw [←actualComparisonRegionChoicesCAR432]
  unfold actualComparisonRegionPolynomial actualComparisonCanonicalSymbol
  simp [map_list_sum]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualWholeComparisonSymbolChoices432
