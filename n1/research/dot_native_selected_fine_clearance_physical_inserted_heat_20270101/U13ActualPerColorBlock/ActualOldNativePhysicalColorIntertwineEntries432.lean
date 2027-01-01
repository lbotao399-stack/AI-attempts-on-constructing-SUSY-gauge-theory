import ActualOldNativePhysicalColorBlockTraceGauge432
/-! Exact effective block matrix equality from each actual complete
color-row intertwining relation. Physical labels are not unfolded. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
open Matrix
variable {E F:Type}[Fintype E][DecidableEq E][Fintype F][DecidableEq F]
local notation "B"=>actualOldNativePhysicalColorBlock432
theorem actualOldNativePhysicalColorIntertwineEntries432(g:E→SU2)(h:F→SU2)
    (L L':Matrix (F×Fin 3) (E×Fin 3) ℝ)
    (hRow:∀p:F,∀c:Fin 3,∀q:E×Fin 3,
      (∑k:Fin 3,adjColor (g q.1) k q.2*L' (p,c) (q.1,k))=
        ∑k:Fin 3,adjColor (h p) c k*L (p,k) q):
    L'*B g=B h*L:=by
  ext ⟨p,c⟩ ⟨e,d⟩
  simpa [Matrix.mul_apply,actualOldNativePhysicalColorBlock432,actualOldNativeAdjointReal432,Fintype.sum_prod_type,
    ite_mul,mul_ite,eq_comm,mul_comm] using hRow p c (e,d)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalColorIntertwineEntries432
