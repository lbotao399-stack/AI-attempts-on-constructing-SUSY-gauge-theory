import XuGap.TensorLaw
import XuGap.DottedDiagonal

/-!
# Double symmetric powers under a real longitudinal boost
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {m n : ℕ}

def pairWeight (i : Fin (m+1) × Fin (n+1)) : ℝ :=
  ((m:ℝ)/2 - i.1.val) + ((n:ℝ)/2 - i.2.val)

def slotStretch (m n : ℕ) (t : ℝ) : Module.End ℂ (BiSpin m n) where
  toFun x i := (Real.exp (t*pairWeight i) : ℂ) * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring

theorem spinPower_long (t : ℝ) (u : WeylPair) (i : Fin (m+1)) :
    spinPower m (longSpin (Real.exp (t/2) : ℂ)⁻¹ u) i =
      (Real.exp (t*((m:ℝ)/2 - i.val)):ℂ) * spinPower m u i := by
  rw [← dotted_power_scale]
  simp only [spinPower,longSpin,LinearMap.coe_mk,AddHom.coe_mk,inv_inv,
    Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow]
  ring

theorem slotStretch_power (t : ℝ) (u d : WeylPair) :
    slotStretch m n t (spinPairPower m n u d) =
      spinPairPower m n (longSpin (Real.exp (t/2) : ℂ)⁻¹ u)
        (longSpin (Real.exp (t/2) : ℂ)⁻¹ d) := by
  ext i
  simp only [slotStretch,LinearMap.coe_mk,AddHom.coe_mk,spinPairPower,spinPower_long,
    pairWeight,mul_add,Real.exp_add,Complex.ofReal_mul]
  ring

theorem slotStretch_basis (t : ℝ) (i : Fin (m+1) × Fin (n+1)) :
    slotStretch m n t (Pi.basisFun ℂ _ i) =
      (Real.exp (t*pairWeight i):ℂ) • Pi.basisFun ℂ _ i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [slotStretch]
  simp [slotStretch,Pi.basisFun_apply,Pi.single_apply,h,Ne.symm h]

#print axioms XuGap.spinPower_long
#print axioms XuGap.slotStretch_power
#print axioms XuGap.slotStretch_basis

end XuGap
