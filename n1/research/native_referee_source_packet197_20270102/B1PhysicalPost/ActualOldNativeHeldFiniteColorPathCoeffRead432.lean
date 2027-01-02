import ActualOldNativeHeldFiniteColorPath432
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
noncomputable section
variable {Z I J K Q Read:Type}
variable (A:ActualCountableColorPath I J Read)(B:Z→ActualCountableColorPath I J Read)
variable (agree:Z→Read→Prop)
variable (h:∀z,ActualCountablePathReadAgreement432 A (B z) (agree z))
variable (F:∀i j,Finset (A.Path i j))(f:K≃I×Fin 3)(g:Q≃J×Fin 3)
local notation "Fam"=>actualOldNativeHeldFiniteColorPath432 A B agree h F f g

def actualOldNativeHeldFiniteColorPathReadList432 (i:K)(j:Q)(p:(Fam).shape.Path i j):List Read:=
  A.reads (f i).1 (g j).1 p.1

theorem actualOldNativeHeldFiniteColorPathCoeffRead432(z:Z)(i:K)(j:Q)
    (p:(Fam).shape.Path i j)
    (hp:∀r∈actualOldNativeHeldFiniteColorPathReadList432 A B agree h F f g i j p,agree z r):
    (Fam).shape.coef i j p=(Fam).coeff z i j p:=by
  exact congrArg (fun C:ActualColorBlock=>C (f i).2 (g j).2)
    ((h z).coefficient (f i).1 (g j).1 p.1 hp)

theorem actualOldNativeHeldFiniteColorPathCoeffCrossRead432(z0 z:Z)(i:K)(j:Q)
    (p:(Fam).shape.Path i j)
    (h0:∀r∈actualOldNativeHeldFiniteColorPathReadList432 A B agree h F f g i j p,agree z0 r)
    (hp:∀r∈actualOldNativeHeldFiniteColorPathReadList432 A B agree h F f g i j p,agree z r):
    (Fam).coeff z0 i j p=(Fam).coeff z i j p:=
  (actualOldNativeHeldFiniteColorPathCoeffRead432 A B agree h F f g z0 i j p h0).symm.trans
    (actualOldNativeHeldFiniteColorPathCoeffRead432 A B agree h F f g z i j p hp)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldFiniteColorPathCoeffRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldFiniteColorPathCoeffCrossRead432
