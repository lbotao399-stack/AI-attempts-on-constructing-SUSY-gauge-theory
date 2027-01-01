import ActualOldNativeSelectedGramBindingUnified432
import ActualOldNativeColorCompletedGramGauge432
/-! Exact original fullSelectedGram reindex of rows and color-complete
physical inactive identity. No modification of actual w.coeff. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
open Matrix
open scoped Matrix BigOperators
variable {I E F R:Type}[Fintype E][DecidableEq E][Fintype F][DecidableEq F][Fintype R]
local notation "C"=>E×Fin 3
local notation "J"=>F×Fin 3
theorem actualOldNativeFullSelectedGramColorMatrix432(w:Windows I C)(A:Rows C R)(e:J≃R)
    (active:E→Bool)(ha:∀q:C,q∈w.active↔active q.1=true):
    let L:Matrix J C ℝ:=fun r q=>w.coeff A (e r) q
    Lᵀ*L+actualOldNativeInactiveColorIdentity432 active=fullSelectedGram w A:=by
  intro L
  ext q p
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,fullSelectedGram,actualOldNativeInactiveColorIdentity432,ha]
  have he:(∑r:J,L r q*L r p)=∑r:R,w.coeff A r q*w.coeff A r p:=e.sum_comp (fun r:R=>w.coeff A r q*w.coeff A r p)
  rw [he]
  cases h:active q.1 <;> simp [h]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFullSelectedGramColorMatrix432
