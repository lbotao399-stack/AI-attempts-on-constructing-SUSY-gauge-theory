import EbYHeat
import EbYShift

/-! Iterated forward differences gain one factor of the time per power.
This is proved on the free module in the seminorm of the reflection quotient. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift
namespace SlabTransfer
variable {T : Theory} {I : Type} {C : ℝ≥0 → I → I} {E : I → T.U.smooth}
variable {B : T.U.BorelCalculus}

theorem one_drop (g : ShiftedWords B C E) {t : ℝ≥0} (h : 0 < t) (k : ℕ) (x : I →₀ ℂ) :
    ‖(T.U.energy k (WordEstimate.read E ((1 - shift C t) x)) : T.H)‖ ≤
      (t : ℝ) * ‖(T.U.energy (k+1) (WordEstimate.read E x) : T.H)‖ := by
  rw [LinearMap.sub_apply,Module.End.one_apply,map_sub,map_sub,shift_read g h,heat_energy,
    Submodule.coe_sub,Nat.add_comm k 1,sum_energy T 1 k]
  exact drop_heat B (show 0 < (t : ℝ) from h) _

theorem power : PowerClaim := by
  intro T B I C E g t h m x
  induction m generalizing x with
  | zero =>
    rw [pow_zero,Module.End.one_apply,pow_zero,one_mul]
    exact le_rfl
  | succ m ih =>
    rw [pow_succ,Module.End.mul_apply,pow_succ,mul_assoc]
    exact (ih _).trans (mul_le_mul_of_nonneg_left (one_drop g h m x) (by positivity))

#print axioms SlabTransfer.one_drop
#print axioms SlabTransfer.power
end SlabTransfer
