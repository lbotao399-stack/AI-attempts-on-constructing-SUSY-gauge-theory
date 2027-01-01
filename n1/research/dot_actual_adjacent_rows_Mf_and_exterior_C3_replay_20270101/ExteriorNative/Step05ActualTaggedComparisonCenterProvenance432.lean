import Step05ActualTaggedRawCenterComponentParity432

/-! Original comparison CAR symbol uses changeForm of the NEGATIVE
half-CAR form from actual Clifford quadratic to exterior, without
raw reverse. Same indexed roster now has positive contraction. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open CliffordAlgebra
variable {I V Y:Type*}[AddCommGroup V][Module ℂ V]

def actualComparisonCliffordVectorWord432 (Q:QuadraticForm ℂ V)(l:List V):
    CliffordAlgebra Q:=(l.map (CliffordAlgebra.ι Q)).prod

theorem actualComparisonChangeRosterValue432 (Q:QuadraticForm ℂ V)
    (B':LinearMap.BilinForm ℂ V)(hB:B'.toQuadraticMap=(0:QuadraticForm ℂ V)-Q)
    (l:List V):
    actualRawCenterTermSum432 (actualRawCenterChangeRoster432 B' l)=
      changeForm hB (actualComparisonCliffordVectorWord432 Q l):=by
  induction l with
  | nil=>simp [actualRawCenterChangeRoster432,actualRawCenterTermSum432,
      actualRawCenterTermValue432,actualExteriorVectorWord432,
      actualComparisonCliffordVectorWord432]
  | cons v l ih=>
    rw [actualRawCenterChangeRoster432,actualRawCenterTermSumAppend432,
      actualRawCenterTermPrependSum432,actualRawCenterChangeContractSum432,ih]
    change _=changeForm hB (CliffordAlgebra.ι Q v*actualComparisonCliffordVectorWord432 Q l)
    rw [changeForm_ι_mul]
    exact (sub_eq_add_neg _ _).symm

def actualTaggedComparisonCenter432 (v:I→V)(B:LinearMap.BilinForm ℂ V)(l:List I):
    List (ActualTaggedRawCenteredTerm432 I):=
  actualTaggedRawCenter432 v (-B) l

theorem actualTaggedComparisonCenterValue432 (v:I→V)(Q:QuadraticForm ℂ V)
    (B:LinearMap.BilinForm ℂ V)(hB:(-B).toQuadraticMap=(0:QuadraticForm ℂ V)-Q)
    (l:List I):
    actualRawCenterTermSum432
      ((actualTaggedComparisonCenter432 v B l).map (actualTaggedRawCenterForget432 v))=
      changeForm hB (actualComparisonCliffordVectorWord432 Q (l.map v)):=by
  unfold actualTaggedComparisonCenter432
  rw [actualTaggedRawCenterForgetExact432,actualComparisonChangeRosterValue432 Q (-B) hB]

theorem actualTaggedComparisonCenterContactLocal432 (v:I→V)(B:LinearMap.BilinForm ℂ V)
    (site:I→Y)(hlocal:∀i j,B (v i) (v j)≠0→site i=site j)(l:List I):
    ∀t∈actualTaggedComparisonCenter432 v B l,t.scalar≠0→
      ∀p∈t.contacts,site p.1=site p.2:=by
  intro t ht hn p hp
  apply hlocal p.1 p.2
  have h:=actualTaggedRawCenterContactsNonzero432 v (-B) l t ht hn p hp
  simpa using h

theorem actualTaggedComparisonCenterComponentParity432 [DecidableEq Y]
    (v:I→V)(B:LinearMap.BilinForm ℂ V)(component:I→Y)(r:Y)
    (hlocal:∀i j,B (v i) (v j)≠0→component i=component j)
    (l:List I)(t:ActualTaggedRawCenteredTerm432 I)
    (ht:t∈actualTaggedComparisonCenter432 v B l)(hn:t.scalar≠0):
    (t.survivors.filter (fun i=>component i=r)).length%2=
      (l.filter (fun i=>component i=r)).length%2:=
  actualTaggedRawCenterComponentParity432 component r l t.survivors t.contacts
    (actualTaggedRawCenterNodes432 v (-B) l t ht)
    (actualTaggedComparisonCenterContactLocal432 v B component hlocal l t ht hn)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualTaggedComparisonCenterValue432
#print axioms Step17Source.Occupied.HardTwo.actualTaggedComparisonCenterComponentParity432

