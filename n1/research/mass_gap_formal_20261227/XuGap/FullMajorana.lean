import XuGap.MajoranaSymmetry

/-!
# A single full Majorana field

K is the spin part of the antiunitary operation. C = -K χ is
the charge matrix. There are no projected spin or colour slots.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm Kronecker
namespace XuGap

variable {n : ℕ} [NeZero n]

def spinReal (n : ℕ) [NeZero n] : CBlock (FullSlot n) := liftSpin n boxJ

def spinGrade (n : ℕ) [NeZero n] : CBlock (FullSlot n) := liftSpin n boxChir

def chargeForm (n : ℕ) [NeZero n] : CBlock (FullSlot n) := -(spinReal n * spinGrade n)

theorem spinReal_star : star (spinReal n) = -spinReal n := by
  rw [spinReal, liftSpin_star, boxJ_star, liftSpin_neg]

theorem spinReal_bar : barBlock (spinReal n) = spinReal n := by
  rw [spinReal, liftSpin_bar, boxJ_bar]

theorem spinReal_square : spinReal n * spinReal n = -1 := by
  rw [spinReal, liftSpin_mul, boxJ_square, liftSpin_neg, liftSpin_one]

theorem spinReal_unitary : spinReal n ∈ unitary _ := by
  rw [unitary.mem_iff, spinReal_star, neg_mul, mul_neg, spinReal_square, neg_neg]
  exact ⟨rfl, rfl⟩

theorem spinReal_transpose : (spinReal n)ᵀ = -spinReal n := by
  rw [← barBlock_star_transpose, spinReal_star, barBlock_neg, spinReal_bar]

theorem spinReal_det (n : ℕ) [NeZero n] : (spinReal n).det = 1 := by
  have he : skewTwo.det = 1 := by simp [skewTwo, det_fin_two]
  simp only [spinReal, liftSpin, boxJ, det_kronecker, det_one, he, one_pow, one_mul]

theorem spinGrade_star : star (spinGrade n) = spinGrade n := by
  rw [spinGrade, liftSpin_star, boxChir_star]

theorem spinGrade_square : spinGrade n * spinGrade n = 1 := by
  rw [spinGrade, liftSpin_mul, boxChir_square, liftSpin_one]

theorem spinGrade_bar : barBlock (spinGrade n) = spinGrade n := by
  rw [spinGrade, liftSpin_bar, boxChir_bar]

theorem spinGrade_commute : spinReal n * spinGrade n = spinGrade n * spinReal n := by
  rw [spinReal, spinGrade, liftSpin_mul, liftSpin_mul, boxJ_commute.eq]

theorem chargeForm_bar : barBlock (chargeForm n) = chargeForm n := by
  rw [chargeForm, barBlock_neg, barBlock_mul, spinReal_bar, spinGrade_bar]

theorem chargeForm_star : star (chargeForm n) = -chargeForm n := by
  rw [chargeForm, star_neg, StarMul.star_mul, spinGrade_star, spinReal_star,
    mul_neg, spinGrade_commute]

theorem chargeForm_transpose : (chargeForm n)ᵀ = -chargeForm n := by
  rw [← barBlock_star_transpose, chargeForm_star, barBlock_neg, chargeForm_bar]

theorem chargeForm_commute : spinReal n * chargeForm n = chargeForm n * spinReal n := by
  rw [chargeForm, mul_neg, neg_mul, mul_assoc, ← spinGrade_commute]

theorem chargeForm_unitary : chargeForm n ∈ unitary _ := by
  have h := (physicalFrame (1 : BoxGauge n)).grade_unitary
  change spinGrade n ∈ unitary _ at h
  have hm := (unitary _).mul_mem (spinReal_unitary (n := n)) h
  simpa only [chargeForm, unitary.mem_iff, star_neg, neg_mul_neg] using hm

theorem physical_step_reality (U : BoxGauge n) (i : Fin 4) :
    respectsJ (spinReal n) ((physicalFrame U).step i) := by
  change fullShift U i * spinReal n = spinReal n * barBlock (fullShift U i)
  rw [fullShift_real]
  exact (fullShift_liftSpin U i boxJ).eq

theorem physical_spin_reality (U : BoxGauge n) (i : Fin 4) :
    respectsJ (spinReal n) ((physicalFrame U).spin i) := by
  change liftSpin n (boxGamma i) * spinReal n = spinReal n * barBlock (liftSpin n (boxGamma i))
  rw [spinReal, liftSpin_bar, liftSpin_mul, liftSpin_mul, boxJ_gamma]

theorem physical_grade_reality (U : BoxGauge n) :
    respectsJ (spinReal n) (physicalFrame U).grade := by
  change spinGrade n * spinReal n = spinReal n * barBlock (spinGrade n)
  rw [spinGrade_bar, spinGrade_commute]

theorem physical_kernel_reality (U : BoxGauge n) :
    respectsJ (spinReal n) (physicalFrame U).kernel := by
  have h₁ := respectsJ.one (spinReal n)
  have hi (i : Fin 4) : respectsJ (spinReal n) ((physicalFrame U).direction i) := by
    have ht := physical_step_reality U i
    have hd := ht.adjoint spinReal_unitary
    exact (h₁.sub ((ht.add hd).scale _)).add
      ((physical_spin_reality U i).mul ((ht.sub hd).scale _))
  unfold SpinTransport.kernel SpinTransport.negativeWilson
  rw [Fin.sum_univ_four]
  exact (physical_grade_reality U).mul
    (h₁.neg.add ((((hi 0).add (hi 1)).add (hi 2)).add (hi 3)))

theorem physicalOverlap_reality (U : BoxGauge n) :
    respectsJ (spinReal n) (physicalOverlap U) := by
  have h := (physical_kernel_reality U).polar spinReal_unitary (physicalFrame U).kernel_star
  exact ((respectsJ.one _).add ((physical_grade_reality U).mul h)).scale _

/-- Real mass continuation. The weight only uses m = 0. -/
def massiveOverlap (U : BoxGauge n) (m : ℝ) : CBlock (FullSlot n) :=
  m • (1 : CBlock (FullSlot n)) + (1 - m) • physicalOverlap U

theorem massiveOverlap_zero (U : BoxGauge n) : massiveOverlap U 0 = physicalOverlap U := by
  simp [massiveOverlap]

theorem massiveOverlap_one (U : BoxGauge n) : massiveOverlap U 1 = 1 := by
  simp [massiveOverlap]

theorem massiveOverlap_reality (U : BoxGauge n) (m : ℝ) :
    respectsJ (spinReal n) (massiveOverlap U m) :=
  ((respectsJ.one _).scale _).add ((physicalOverlap_reality U).scale _)

theorem massiveOverlap_grade (U : BoxGauge n) (m : ℝ) :
    star (massiveOverlap U m) * spinGrade n = spinGrade n * massiveOverlap U m := by
  have hh : star (physicalOverlap U) * spinGrade n = spinGrade n * physicalOverlap U :=
    (physicalFrame U).half_grade
  simp only [massiveOverlap, star_add, star_smul, star_trivial, star_one, add_mul, mul_add,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, hh]

theorem massiveOverlap_charge (U : BoxGauge n) (m : ℝ) :
    (massiveOverlap U m)ᵀ * chargeForm n = chargeForm n * massiveOverlap U m := by
  have hh := (massiveOverlap_reality U m).transpose spinReal_unitary spinReal_bar
  rw [chargeForm, mul_neg, neg_mul, ← mul_assoc, hh, mul_assoc, massiveOverlap_grade, mul_assoc]

def majoranaMatrix (U : BoxGauge n) (m : ℝ) : CBlock (FullSlot n) :=
  chargeForm n * massiveOverlap U m

theorem majoranaMatrix_skew (U : BoxGauge n) (m : ℝ) :
    (majoranaMatrix U m)ᵀ = -majoranaMatrix U m := by
  rw [majoranaMatrix, transpose_mul, chargeForm_transpose, mul_neg, massiveOverlap_charge]

theorem majoranaMatrix_conjugate (U : BoxGauge n) (m : ℝ) :
    barBlock (majoranaMatrix U m) =
      (spinReal n)ᵀ * majoranaMatrix U m * spinReal n := by
  have h := massiveOverlap_reality U m
  unfold respectsJ at h
  rw [majoranaMatrix, barBlock_mul, chargeForm_bar, spinReal_transpose,
    neg_mul, neg_mul, mul_assoc, mul_assoc, h, ← mul_assoc (chargeForm n),
    ← chargeForm_commute, ← mul_assoc (spinReal n), ← mul_assoc (spinReal n), spinReal_square, neg_mul, one_mul, neg_mul, neg_neg]

end XuGap

#print axioms XuGap.spinReal_star
#print axioms XuGap.spinReal_bar
#print axioms XuGap.spinReal_square
#print axioms XuGap.spinReal_unitary
#print axioms XuGap.spinReal_transpose
#print axioms XuGap.spinReal_det
#print axioms XuGap.spinGrade_star
#print axioms XuGap.spinGrade_square
#print axioms XuGap.spinGrade_bar
#print axioms XuGap.spinGrade_commute
#print axioms XuGap.chargeForm_bar
#print axioms XuGap.chargeForm_star
#print axioms XuGap.chargeForm_transpose
#print axioms XuGap.chargeForm_commute
#print axioms XuGap.chargeForm_unitary
#print axioms XuGap.physical_step_reality
#print axioms XuGap.physical_spin_reality
#print axioms XuGap.physical_grade_reality
#print axioms XuGap.physical_kernel_reality
#print axioms XuGap.physicalOverlap_reality
#print axioms XuGap.massiveOverlap_zero
#print axioms XuGap.massiveOverlap_one
#print axioms XuGap.massiveOverlap_reality
#print axioms XuGap.massiveOverlap_grade
#print axioms XuGap.massiveOverlap_charge
#print axioms XuGap.majoranaMatrix_skew
#print axioms XuGap.majoranaMatrix_conjugate
