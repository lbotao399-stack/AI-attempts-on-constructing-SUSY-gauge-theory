import ActualFiniteColorPathReadRegistry432
import ActualCountablePathReadAgreement432

/-! A finite actual selected path roster can be reused on a
second held chart using the actual path shape equivalence.
The finite PathMatrix path TYPE is literally the old roster,
so the actual generated assignment stays the same. Numerical
coefficients/read lists are the new chart's actual primitive
via that shape. No resampling or summing unchosen paths. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
noncomputable section
variable {I J Read:Type}

def actualFiniteColorChartMatrix432
    (A B:ActualCountableColorPath I J Read)
    (shape:∀i j,A.Path i j≃B.Path i j)
    (F:∀i j,Finset (A.Path i j)):PathMatrix (I×Fin 3) (J×Fin 3) where
  Path:= (actualFiniteColorPathMatrix432 A F).Path
  finite:= (actualFiniteColorPathMatrix432 A F).finite
  coef i j p:=B.coeff i.1 j.1 (shape i.1 j.1 p.1) i.2 j.2
  weight i j p:=B.weight i.1 j.1 (shape i.1 j.1 p.1)
  weight_nonneg i j p:=B.weight_nonneg i.1 j.1 (shape i.1 j.1 p.1)

def actualFiniteColorChartReads432
    (A B:ActualCountableColorPath I J Read)
    (shape:∀i j,A.Path i j≃B.Path i j)
    (F:∀i j,Finset (A.Path i j)):
    ActualPathReadRegistry432 (actualFiniteColorChartMatrix432 A B shape F) Read:=
  fun i j p=>B.reads i.1 j.1 (shape i.1 j.1 p.1)

theorem actualFiniteColorChartReadEq432
    (A B:ActualCountableColorPath I J Read)(agree:Read→Prop)
    (h:ActualCountablePathReadAgreement432 A B agree)
    (F:∀i j,Finset (A.Path i j))(i:I×Fin 3)(j:J×Fin 3)
    (p:(actualFiniteColorPathMatrix432 A F).Path i j):
    actualFiniteColorPathReads432 A F i j p=
      actualFiniteColorChartReads432 A B h.shape F i j p:=
  h.sameReads i.1 j.1 p.1

theorem actualFiniteColorChartWeightEq432
    (A B:ActualCountableColorPath I J Read)(agree:Read→Prop)
    (h:ActualCountablePathReadAgreement432 A B agree)
    (F:∀i j,Finset (A.Path i j))(i:I×Fin 3)(j:J×Fin 3)
    (p:(actualFiniteColorPathMatrix432 A F).Path i j):
    (actualFiniteColorPathMatrix432 A F).weight i j p=
      (actualFiniteColorChartMatrix432 A B h.shape F).weight i j p:=
  h.sameWeight i.1 j.1 p.1

theorem actualFiniteColorChartCoeffEq432
    (A B:ActualCountableColorPath I J Read)(agree:Read→Prop)
    (h:ActualCountablePathReadAgreement432 A B agree)
    (F:∀i j,Finset (A.Path i j))(i:I×Fin 3)(j:J×Fin 3)
    (p:(actualFiniteColorPathMatrix432 A F).Path i j)
    (hp:∀e∈actualFiniteColorPathReads432 A F i j p,agree e):
    (actualFiniteColorPathMatrix432 A F).coef i j p=
      (actualFiniteColorChartMatrix432 A B h.shape F).coef i j p:=by
  exact congrArg (fun Q:ActualColorBlock=>Q i.2 j.2)
    (h.coefficient i.1 j.1 p.1 hp)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFiniteColorChartCoeffEq432
