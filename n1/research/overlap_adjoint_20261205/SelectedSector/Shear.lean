import SelectedSector.LabelLine
import XuGap.PolarAction

/-! The two elementary spin shear matrices. Their conjugate
parameters are independent after polynomial continuation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

def elementary (i : Bool) (z : ℂ) : Module.End ℂ WeylPair where
  toFun x := if i then ![x 0 + z*x 1,x 1] else ![x 0,x 1 + z*x 0]
  map_add' x y := by ext j; cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by ext j; cases i <;> fin_cases j <;> simp <;> ring

theorem elementary_det (i : Bool) (z : ℂ) : unitSpin (elementary i z) := by
  cases i <;> simp [unitSpin,elementary,spinUnit,Pi.single_apply]

theorem elementary_zero (i : Bool) : elementary i 0 = 1 := by
  ext v j
  cases i <;> fin_cases j <;> simp [elementary]

theorem elementary_mul (i : Bool) (z w : ℂ) :
    elementary i z * elementary i w = elementary i (z+w) := by
  ext v j
  cases i <;> fin_cases j <;> simp [elementary,Module.End.mul_apply] <;> ring

theorem elementary_star (i : Bool) (z : ℂ) :
    dottedMap (elementary i z) = elementary i (conj z) := by
  ext v j
  cases i <;> fin_cases j <;> simp [elementary,dottedMap]

theorem elementary_lines (i : Bool) (u : WeylPair) (j : Fin 2)
    {c : ℂ → ℂ → ℂ} (h : OnLines c) :
    OnLines (fun x y => elementary i (c x y) u j) := by
  cases i <;> fin_cases j <;> simp only [elementary,LinearMap.coe_mk,AddHom.coe_mk,
    Bool.false_eq_true,if_false,if_true,Matrix.cons_val_zero,Matrix.cons_val_one]
  · exact fixed_lines _
  · exact (fixed_lines _).add (h.mul (fixed_lines _))
  · exact (fixed_lines _).add (h.mul (fixed_lines _))
  · exact fixed_lines _

theorem paired_label (i : Bool) (m n : ℕ) (u d : WeylPair) :
    PolynomialLabel (fun x y => spinPairPower m n (elementary i x u) (elementary i y d)) := by
  apply finite_label
  intro j
  unfold spinPairPower spinPower
  exact (((elementary_lines i u 0 first_lines).pow _).mul
    ((elementary_lines i u 1 first_lines).pow _)).mul
    (((elementary_lines i d 0 last_lines).pow _).mul ((elementary_lines i d 1 last_lines).pow _))

#print axioms XuGap.SelectedSector.elementary
#print axioms XuGap.SelectedSector.elementary_det
#print axioms XuGap.SelectedSector.elementary_zero
#print axioms XuGap.SelectedSector.elementary_mul
#print axioms XuGap.SelectedSector.elementary_star
#print axioms XuGap.SelectedSector.elementary_lines
#print axioms XuGap.SelectedSector.paired_label
end XuGap.SelectedSector
