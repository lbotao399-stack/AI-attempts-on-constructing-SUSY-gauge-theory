import D4Bridge.IntegralReaders
import XuGap.SlotTable

/-! A fixed expansion into ordinary angular monomials for every linear row, including arbitrary algebraic values. The same expansion works at the isolated constant input. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {V : Type} [AddCommGroup V] [Module ℂ V] {d m n : ℕ}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite

def angularRecovery (d : ℕ) : (AngleIndex d → ℂ) →ₗ[ℂ] ModeInput d :=
  ((readAll d).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (read_injective d))).choose

theorem recover_input (p : ModeInput d) : angularRecovery d (readAll d p) = p :=
  LinearMap.congr_fun
    ((readAll d).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (read_injective d))).choose_spec p

def angularColumns (u : ModeInput d →ₗ[ℂ] V) (i : AngleIndex d) : V :=
  u (angularRecovery d (Pi.single i 1))

theorem angular_columns (u : ModeInput d →ₗ[ℂ] V) :
    angularPolynomial (angularColumns u) = u := by
  apply LinearMap.ext
  intro p
  have e : (∑ i, monomialReader i p • (Pi.single i 1 : AngleIndex d → ℂ)) = readAll d p := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply,readAll]
  simp only [angularPolynomial,angularColumns,LinearMap.sum_apply,LinearMap.smulRight_apply,
    ← map_smul,← map_sum,e,recover_input]

#print axioms XuGap.NativeSchwartz.angularRecovery
#print axioms XuGap.NativeSchwartz.recover_input
#print axioms XuGap.NativeSchwartz.angularColumns
#print axioms XuGap.NativeSchwartz.angular_columns
end XuGap.NativeSchwartz
