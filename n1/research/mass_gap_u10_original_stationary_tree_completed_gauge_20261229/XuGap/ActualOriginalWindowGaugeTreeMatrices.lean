import XuGap.ActualOriginalWindowGaugeTreeChartOnto
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {s r b m:Type} [Fintype r] [Fintype b] [Fintype m] [DecidableEq r] [DecidableEq b]
/-- Literal actual root lift and positive-oriented path incidence
matrix, retaining every repeated bond in the original tree path. -/
def actualWindowGaugeRootMatrix (rt:s → r):Matrix s r ℝ:=
  fun x k=>if rt x=k then 1 else 0
def actualWindowGaugePathMatrix (path:s → List b):Matrix s b ℝ:=
  fun x j=>((path x).map (fun k=>if k=j then (1:ℝ) else 0)).sum
theorem actualWindowGaugeRootMatrix_read (rt:s → r) (f:r→ℝ):
    (actualWindowGaugeRootMatrix rt).mulVec f=f∘rt:=by
  funext x
  simp [actualWindowGaugeRootMatrix,Matrix.mulVec,dotProduct,ite_mul]
theorem actualWindowGaugeRootMatrix_injective (rt:s → r) (site:r → s)
    (hroot:∀ k,rt (site k)=k):
    Function.Injective (actualWindowGaugeRootMatrix rt).mulVec:=by
  intro f g hfg
  rw [actualWindowGaugeRootMatrix_read,actualWindowGaugeRootMatrix_read] at hfg
  funext k
  simpa [Function.comp_def,hroot] using congrFun hfg (site k)
theorem actualWindowGaugePathMatrix_read (path:s → List b) (v:b→ℝ):
    (actualWindowGaugePathMatrix path).mulVec v=(fun x=>(List.map v (path x)).sum):=by
  funext x
  change (∑ j, ((path x).map (fun k=>if k=j then (1:ℝ) else 0)).sum*v j)=_
  induction path x with
  | nil=>simp
  | cons k L ih=>
      simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
      rw [ih]
      simp [ite_mul,eq_comm]
omit [Fintype r] [DecidableEq r] in
theorem actualWindowGaugePathLift_read (path:s → List b) (rt:s → r)
    (Vt:Matrix b m ℝ) (c:m→ℝ):
    ((actualWindowGaugePathMatrix path)*Vt).mulVec c=
      actualWindowGaugeTreeLift rt path (Vt.mulVec c) 0:=by
  rw [←Matrix.mulVec_mulVec,actualWindowGaugePathMatrix_read]
  funext x
  simp [actualWindowGaugeTreeLift]
#print axioms actualWindowGaugeRootMatrix_read
#print axioms actualWindowGaugeRootMatrix_injective
#print axioms actualWindowGaugePathMatrix_read
#print axioms actualWindowGaugePathLift_read
end
end XuGap
