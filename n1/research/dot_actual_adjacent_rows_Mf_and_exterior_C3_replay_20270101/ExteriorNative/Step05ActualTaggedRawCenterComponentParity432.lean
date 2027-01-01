import Step05ActualTaggedRawCenterProvenance432
import Lean.Elab.Tactic.Omega

/-! Original numbered raw centered word parity restricted to a
true graph component. Both endpoints of each live contact share
that component; filtering the exact tag partition removes pairs. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
variable {I Y:Type*}[DecidableEq Y]

theorem actualTaggedContactNodeFilterEven432 (component:I→Y)(r:Y)
    (pairs:List (I×I))
    (h:∀p∈pairs,component p.1=component p.2):
    ((actualTaggedRawContactNodes432 pairs).filter (fun i=>component i=r)).length%2=0:=by
  induction pairs with
  | nil=>rfl
  | cons p l ih=>
    have hp:=h p (by simp)
    have hl:=ih (fun q hq=>h q (by simp [hq]))
    simp only [actualTaggedRawContactNodes432,List.flatMap_cons,List.filter_append,
      List.length_append,List.filter_cons]
    by_cases hpr:component p.1=r
    · have hqr:component p.2=r:=hp.symm.trans hpr
      simpa [actualTaggedRawContactNodes432,hpr,hqr] using hl
    · have hqr:component p.2≠r:=fun hh=>hpr (hp.trans hh)
      simpa [actualTaggedRawContactNodes432,hpr,hqr] using hl

theorem actualTaggedRawCenterComponentParity432 (component:I→Y)(r:Y)
    (l survivors:List I)(pairs:List (I×I))
    (hpartition:(survivors++actualTaggedRawContactNodes432 pairs).Perm l)
    (hlocal:∀p∈pairs,component p.1=component p.2):
    (survivors.filter (fun i=>component i=r)).length%2=
      (l.filter (fun i=>component i=r)).length%2:=by
  have he:((survivors++actualTaggedRawContactNodes432 pairs).filter
      (fun i=>component i=r)).length=(l.filter (fun i=>component i=r)).length:=
    (hpartition.filter _).length_eq
  rw [List.filter_append,List.length_append] at he
  have hpair:=actualTaggedContactNodeFilterEven432 component r pairs hlocal
  omega

variable {V:Type*}[AddCommGroup V][Module ℂ V]
theorem actualTaggedLiveRawWholeCenterComponentParity432
    (v:I→V)(B:LinearMap.BilinForm ℂ V)(component:I→Y)(r:Y)
    (hlocal:∀i j,B (v i) (v j)≠0→component i=component j)
    (l:List I)(t:ActualTaggedRawCenteredTerm432 I)
    (ht:t∈actualTaggedRawWholeCenter432 v B l)(hn:t.scalar≠0):
    (t.survivors.filter (fun i=>component i=r)).length%2=
      (l.filter (fun i=>component i=r)).length%2:=
  actualTaggedRawCenterComponentParity432 component r l t.survivors t.contacts
    (actualTaggedRawWholeCenterNodes432 v B l t ht)
    (actualTaggedRawWholeCenterContactLocal432 v B component hlocal l t ht hn)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualTaggedLiveRawWholeCenterComponentParity432

