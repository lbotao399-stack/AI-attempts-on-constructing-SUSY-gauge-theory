import CommonRing.CommonTable
import CommonRing.MeasuredColumns

/-! Use the same primitive in all sectors. Remove the original phase only on the primitive. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {S : NeutralShell E Y} {ξ : ℂ}
attribute [local instance] CommonPairTable.ug CommonPairTable.um CommonPairTable.uf
variable {P : SeparatedVariation S ξ} (T : CommonPairTable P)

def CommonPairTable.witness (c : FinitePart) : Y := (T.primitive c).choose

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    {I : Type} (sep : Separated I V) (O : WilsonTable A V) (s one : V)
    (send : E →ₗ[ℂ] V)
    (columns : MeasuredColumns T.a (fun j => T.op j T.mean) (sendWithUnit one send) O s)

include sep columns in
theorem CommonPairTable.collision (c : FinitePart) :
    O.collision c s = ξ • one + send (S.variation (T.witness c)) :=
  columns.part sep c (ξ, S.variation (T.witness c)) (T.primitive c).choose_spec

include sep columns in
theorem CommonPairTable.relation (c : FinitePart)
    (lift : Y →ₗ[ℂ] V) (q : Module.End ℂ V)
    (charge : ∀ y, q (lift y) = descentPhase • send (S.variation y)) :
    O.collision c s - ξ • one = q (descentPhase⁻¹ • lift (T.witness c)) := by
  have ne : descentPhase ≠ 0 := Complex.exp_ne_zero _
  rw [T.collision sep O s one send columns,add_sub_cancel_left,map_smul,charge,inv_smul_smul₀ ne]

#print axioms XuGap.NativeSchwartz.CommonPairTable.witness
#print axioms XuGap.NativeSchwartz.CommonPairTable.collision
#print axioms XuGap.NativeSchwartz.CommonPairTable.relation
end XuGap.NativeSchwartz
