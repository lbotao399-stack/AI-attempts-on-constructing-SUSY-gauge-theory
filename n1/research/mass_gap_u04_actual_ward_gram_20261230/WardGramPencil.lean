import XuGap.WardGramActual
import XuGap.EquationUnits

/-!
# The two ordered unitaries on the physical regulator
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01
namespace XuGap.WardGram

variable {n : ℕ}

theorem order_identity : orderedMatrix (1 : Op n) = 1 :=
  map_one (Matrix.reindexAlgEquiv ℂ ℂ (slotOrder n))

theorem order_unitary (A : Op n) (h : star A * A = 1) :
    star (orderedMatrix A) * orderedMatrix A = 1 := by
  change orderedMatrix (star A) * orderedMatrix A = 1
  rw [← order_mul,h,order_identity]

theorem charge_isometry : star (charge (n := n)) * charge = 1 := by
  have h : star chargeSpin = -chargeSpin := by
    rw [charge_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [charge,liftSpin_star,h,liftSpin_neg]
  exact charge_inverse

def first (n : ℕ) := orderedMatrix (charge (n := n))

theorem first_unit (n : ℕ) : star (first n) * first n = 1 :=
  order_unitary _ charge_isometry

variable [NeZero n] (β : ℝ) (U : Config n)

def second := orderedMatrix (charge * (chir * polarity (wilsonH U)))

theorem second_unit (ha : gaugeDensity β U ≠ 0) :
    star (second U) * second U = 1 := by
  apply order_unitary
  rw [star_mul,mul_assoc,← mul_assoc (star charge),charge_isometry,one_mul,
    unitary_factor β U ha]

theorem pencil (m : ℝ) : kernel U m =
    (((1+m)/2:ℝ):ℂ) • first n + (((1-m)/2:ℝ):ℂ) • second U := by
  have h : massive U m = (((1+m)/2:ℝ):ℂ) • (1 : Op n) +
      (((1-m)/2:ℝ):ℂ) • (chir * polarity (wilsonH U)) := by
    unfold massive overlap
    push_cast
    module
  unfold kernel majoranaMatrix
  rw [h,mul_add,mul_smul_comm,mul_smul_comm,mul_one]
  rfl

#print axioms XuGap.WardGram.order_identity
#print axioms XuGap.WardGram.order_unitary
#print axioms XuGap.WardGram.charge_isometry
#print axioms XuGap.WardGram.first
#print axioms XuGap.WardGram.first_unit
#print axioms XuGap.WardGram.second
#print axioms XuGap.WardGram.second_unit
#print axioms XuGap.WardGram.pencil

end XuGap.WardGram
