import Step05ActualCompleteComparisonBranchesWholeSymbol432
noncomputable section
namespace Step17Source.Occupied.Marked
open CliffordAlgebra OriginalActualThreeListArgumentMatrices948 XuGap.ActualWickOrderedRecords851 XuGap.MagneticFock947 Step17Source.Occupied.HardTwo
variable {n:ℕ} {F:Type*}[DecidableEq F] {Owner Read:Type*}
abbrev PhysicalComparisonTerm (F:Type*):=ℂ×List (SignedSlot F)

def actualComparisonRegionPolynomial (terms:List (PhysicalComparisonTerm F)):
    ActualComparisonClifford F:=
  (terms.map fun t=>t.1 • actualComparisonCARWord t.2).sum

def actualWholeComparisonCAR (regions:List (List (PhysicalComparisonTerm F))):
    ActualComparisonClifford F:=
  (regions.map actualComparisonRegionPolynomial).prod

def actualWholeComparisonSymbol (regions:List (List (PhysicalComparisonTerm F))):
    ActualComparisonExterior F:=
  actualComparisonSymbolMap (actualWholeComparisonCAR regions)


abbrev ActualComparisonOccurrenceTerm432 (n:ℕ)(Owner Read:Type*) :=
  ℂ × List (ComparisonOccurrence n Owner Read)

def actualComparisonOccurrenceTermPhysical432 (e:Fin n≃F)
    (t:ActualComparisonOccurrenceTerm432 n Owner Read):PhysicalComparisonTerm F:=
  (t.1,(t.2.map fun a=>(a.mode,a.creation)).map (actualComparisonSignedMode432 e))

def actualComparisonOrderedRegionChoices432 :
    List (List (ActualComparisonOccurrenceTerm432 n Owner Read)) →
      List (ActualComparisonOccurrenceTerm432 n Owner Read)
  | []=>[(1,[])]
  | r::rs=>r.flatMap fun a=>(actualComparisonOrderedRegionChoices432 rs).map fun b=>
      (a.1*b.1,a.2++b.2)

def actualComparisonOccurrenceTermCAR432 (e:Fin n≃F)
    (t:ActualComparisonOccurrenceTerm432 n Owner Read):ActualComparisonClifford F:=
  t.1 • actualComparisonCARWord (actualComparisonOccurrenceTermPhysical432 e t).2

theorem actualComparisonCARWordAppend432 (l r:List (SignedSlot F)):
    actualComparisonCARWord (l++r)=actualComparisonCARWord l*actualComparisonCARWord r:=by
  induction l with
  | nil=>simp [actualComparisonCARWord]
  | cons z l ih=>simp [actualComparisonCARWord,ih,mul_assoc]

theorem actualComparisonOccurrenceTermJoin432 (e:Fin n≃F)
    (a b:ActualComparisonOccurrenceTerm432 n Owner Read):
    actualComparisonOccurrenceTermCAR432 e (a.1*b.1,a.2++b.2)=
      actualComparisonOccurrenceTermCAR432 e a*actualComparisonOccurrenceTermCAR432 e b :=by
  simp [actualComparisonOccurrenceTermCAR432,actualComparisonOccurrenceTermPhysical432,
    List.map_append,actualComparisonCARWordAppend432,smul_smul,mul_comm a.1 b.1]

theorem actualComparisonChoiceJoinSum432 (e:Fin n≃F)
    (a b:List (ActualComparisonOccurrenceTerm432 n Owner Read)):
    ((a.flatMap fun x=>b.map fun y=>(x.1*y.1,x.2++y.2)).map
      (actualComparisonOccurrenceTermCAR432 e)).sum =
      (a.map (actualComparisonOccurrenceTermCAR432 e)).sum *
        (b.map (actualComparisonOccurrenceTermCAR432 e)).sum :=by
  induction a with
  | nil=>simp
  | cons u a ih=>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,List.map_cons,List.sum_cons,add_mul,ih]
    congr 1
    simp only [Function.comp_def,actualComparisonOccurrenceTermJoin432]
    exact List.sum_map_mul_left b (actualComparisonOccurrenceTermCAR432 e) (actualComparisonOccurrenceTermCAR432 e u)

theorem actualComparisonOrderedRegionChoicesCAR432 (e:Fin n≃F)
    (regions:List (List (ActualComparisonOccurrenceTerm432 n Owner Read))):
    ((actualComparisonOrderedRegionChoices432 regions).map (actualComparisonOccurrenceTermCAR432 e)).sum =
      actualWholeComparisonCAR (regions.map fun r=>r.map (actualComparisonOccurrenceTermPhysical432 e)) :=by
  induction regions with
  | nil=>simp [actualComparisonOrderedRegionChoices432,actualComparisonOccurrenceTermCAR432,
      actualComparisonOccurrenceTermPhysical432,actualComparisonCARWord,actualWholeComparisonCAR]
  | cons r rs ih=>
    rw [actualComparisonOrderedRegionChoices432,actualComparisonChoiceJoinSum432,ih]
    simp [actualWholeComparisonCAR,actualComparisonRegionPolynomial,actualComparisonOccurrenceTermCAR432,
      List.map_map,Function.comp_def]
    rfl

def actualComparisonOccurrenceTermBranchSymbol432 (e:Fin n≃F)
    (t:ActualComparisonOccurrenceTerm432 n Owner Read):ActualComparisonExterior F :=
  t.1 • ((completeComparisonBranches t.2).map (actualComparisonModeBranchValue432 e)).sum

theorem actualComparisonOccurrenceTermBranchSymbol432_exact (e:Fin n≃F)
    (t:ActualComparisonOccurrenceTerm432 n Owner Read):
    actualComparisonOccurrenceTermBranchSymbol432 e t =
      actualComparisonSymbolMap (actualComparisonOccurrenceTermCAR432 e t):=by
  unfold actualComparisonOccurrenceTermBranchSymbol432 actualComparisonOccurrenceTermCAR432
  rw [actualCompleteComparisonBranchesWholeSymbol432,map_smul]
  rfl

theorem actualWholeComparisonRegionBranches432 (e:Fin n≃F)
    (regions:List (List (ActualComparisonOccurrenceTerm432 n Owner Read))):
    ((actualComparisonOrderedRegionChoices432 regions).map
      (actualComparisonOccurrenceTermBranchSymbol432 e)).sum =
      actualWholeComparisonSymbol
        (regions.map fun r=>r.map (actualComparisonOccurrenceTermPhysical432 e)):=by
  unfold actualWholeComparisonSymbol
  rw [←actualComparisonOrderedRegionChoicesCAR432, map_list_sum]
  congr 1
  simp [List.map_map,Function.comp_def,actualComparisonOccurrenceTermBranchSymbol432_exact]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualWholeComparisonRegionBranches432
