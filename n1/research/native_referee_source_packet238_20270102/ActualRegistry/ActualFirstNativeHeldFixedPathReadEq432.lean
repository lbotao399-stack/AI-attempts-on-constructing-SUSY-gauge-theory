import ActualOldNativeFixedHeldRoleReadRegistry432
import ActualFirstNativePhysicalSharpReadShape432
/-! Exact selected finite path retains one original base and one keep.
Coefficient locality on two held draws follows the actual composed
path shape; raw equality is paid only on that path's own reads. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedComponentIntegrated851
  OriginalActualCompletePathMatrix948 ActualOldNativeFixedCountableShape432
noncomputable section
set_option quotPrecheck false
variable {Z I J Q R Read:Type}
def ActualFirstNativeHeldPathReadEq432
    (P:ActualOldNativeHeldPathFamily432 Z Q R)
    (reads:ActualPathReadRegistry432 P.shape Read)(x y:Z)(agree:Read→Prop):Prop:=
  ∀i j p,(∀r∈reads i j p,agree r)→P.coeff x i j p=P.coeff y i j p
theorem actualFirstNativeHeldFixedPathReadEq432
    (A:ActualCountableColorPath I J Read)(B:Z→ActualCountableColorPath I J Read)
    (h:∀z,ActualOldNativeFixedCountableShape432 A (B z))
    (F:∀i j,Finset (A.Path i j))(f:Q≃I×Fin 3)(g:R≃J×Fin 3)
    (x y:Z)(agree:Read→Prop)(e:ActualCountablePathReadAgreement432 (B x) (B y) agree)
    (hc:ActualOldNativeShapeComp432 (h x) (fromReadAgreement e) (h y)):
    ActualFirstNativeHeldPathReadEq432 (actualOldNativeHeldFixedShapePath432 A B h F f g)
      (actualOldNativeHeldFixedShapePathReads432 A B h F f g) x y agree:=by
  intro i j p hp
  have hh:=e.coefficient (f i).1 (g j).1 ((h x).shape (f i).1 (g j).1 p.1)
    (fun r hr=>hp r (by rw [actualOldNativeHeldFixedShapePathReadsAt432 A B h F f g x i j p]; exact hr))
  change (B x).coeff (f i).1 (g j).1 ((h x).shape (f i).1 (g j).1 p.1) (f i).2 (g j).2 =
    (B y).coeff (f i).1 (g j).1 ((h y).shape (f i).1 (g j).1 p.1) (f i).2 (g j).2
  have he:=congrArg (fun M=>M (f i).2 (g j).2) hh
  have hcomp:=hc (f i).1 (g j).1 p.1
  change e.shape (f i).1 (g j).1 ((h x).shape (f i).1 (g j).1 p.1)=_ at hcomp
  rw [hcomp] at he
  exact he
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeHeldFixedPathReadEq432
