import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {J:Type}
theorem actualOldNativeFrozenConstInvProduct432(F:Finset J)(s:ℝ):
    (∏_e∈F,(s:ℂ)⁻¹)=((s^F.card:ℝ):ℂ)⁻¹:=by
  rw [Finset.prod_const,inv_pow] <;> norm_cast

theorem actualOldNativeOwnerPartitionCast432(part base sgPow Ftotal:ℝ)
    (h:part=base*sgPow⁻¹*Real.exp (-Ftotal)):
    (part:ℂ)=(base:ℂ)*(sgPow:ℂ)⁻¹*Complex.exp (-(Ftotal:ℂ)):=by
  rw [h]
  push_cast <;> simp only [Complex.ofReal_exp] <;> ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrozenConstInvProduct432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerPartitionCast432
