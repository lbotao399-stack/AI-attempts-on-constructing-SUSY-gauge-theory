import LocalBounds.LabBoost
/-! The laboratory boost is conjugate, in the same SL2 action,
to a fixed real diagonal one. Check both conjugate columns. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

def Compose.diagonalRapidity (t : ℝ) : SL2 :=
  ⟨!![(Real.exp (t/2) : ℂ),0;0,(Real.exp (-(t/2)) : ℂ)],by
    simp [Matrix.det_fin_two,← Complex.exp_add]⟩

theorem Compose.dotted_product (g h : SL2) (x : Z) :
    dottedImage (g*h) x = dottedImage g (dottedImage h x) := by
  apply Prod.ext <;>
    simp [dottedImage,pullSpinor,spinTranspose,spinorProduct,Complex.star_def,
      Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem Compose.dotted_scale_slot (g : SL2) (c : ℂ) (x : Z) :
    dottedImage g (c • x) = c • dottedImage g x := by
  apply Prod.ext <;> simp [dottedImage,pullSpinor,spinorProduct] <;> ring

theorem Compose.dotted_columns (g : SL2) :
    dottedImage g (1,0) = bar (matrixColumn g 0) ∧
    dottedImage g (0,1) = bar (matrixColumn g 1) := by
  simp [dottedImage,pullSpinor,spinTranspose,spinorProduct,Complex.star_def,matrixColumn,bar]

theorem Compose.dotted_ext {g h : SL2}
    (u : dottedImage g (1,0) = dottedImage h (1,0))
    (v : dottedImage g (0,1) = dottedImage h (0,1)) : g = h := by
  rw [(dotted_columns g).1,(dotted_columns h).1] at u
  rw [(dotted_columns g).2,(dotted_columns h).2] at v
  simp only [bar,matrixColumn,Prod.mk.injEq] at u v
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact Complex.conjCLE.injective u.1
  · exact Complex.conjCLE.injective v.1
  · exact Complex.conjCLE.injective u.2
  · exact Complex.conjCLE.injective v.2

theorem Compose.diagonal_columns (t : ℝ) :
    dottedImage (diagonalRapidity t) (1,0) = (Real.exp (t/2) : ℂ) • ((1,0) : Z) ∧
    dottedImage (diagonalRapidity t) (0,1) = (Real.exp (-(t/2)) : ℂ) • ((0,1) : Z) := by
  rw [(dotted_columns _).1,(dotted_columns _).2]
  simp [diagonalRapidity,matrixColumn,bar,-Complex.ofReal_exp]

theorem Compose.diagonal_zero : diagonalRapidity 0 = 1 := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [diagonalRapidity,Matrix.one_apply]

theorem Compose.diagonal_product (t u : ℝ) :
    diagonalRapidity (t+u) = diagonalRapidity t * diagonalRapidity u := by
  apply dotted_ext
  · rw [dotted_product,(diagonal_columns _).1,(diagonal_columns _).1,dotted_scale_slot,
      (diagonal_columns _).1,smul_smul,← Complex.ofReal_mul,← Real.exp_add,add_div,add_comm]
  · rw [dotted_product,(diagonal_columns _).2,(diagonal_columns _).2,dotted_scale_slot,
      (diagonal_columns _).2,smul_smul,← Complex.ofReal_mul,← Real.exp_add,add_div,neg_add_rev]

theorem Compose.diagonal_turn (hz : direction z 0 = 1) (t : ℝ) :
    let r := (spinTurn z (axis_companion hz)).val
    labBoost z t * r = r * diagonalRapidity t := by
  let r := (spinTurn z (axis_companion hz)).val
  have a : dottedImage r (1,0) = z := (dotted_columns r).1.trans (turn_columns _).1
  have b : dottedImage r (0,1) = perp z := (dotted_columns r).2.trans (turn_columns _).2
  apply dotted_ext
  · rw [dotted_product,dotted_product,a,(diagonal_columns _).1,dotted_scale_slot,a,lab_boost_axis hz]
  · rw [dotted_product,dotted_product,b,(diagonal_columns _).2,dotted_scale_slot,b,lab_boost_partner hz]

#print axioms XuGap.Compose.dotted_product
#print axioms XuGap.Compose.dotted_scale_slot
#print axioms XuGap.Compose.dotted_columns
#print axioms XuGap.Compose.dotted_ext
#print axioms XuGap.Compose.diagonal_columns
#print axioms XuGap.Compose.diagonal_zero
#print axioms XuGap.Compose.diagonal_product
#print axioms XuGap.Compose.diagonal_turn
end XuGap
