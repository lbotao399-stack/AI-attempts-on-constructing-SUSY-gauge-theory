import XuGap.Sprint01BerezinDerivative
import XuGap.Sprint01MassGenerator

/-!
# The physical first derivative is the marked, rescaled ket

Both coefficients solve the linearized equation with the same boundary
value. Volume descent gives equality even when the vacuum vanishes.
-/
noncomputable section
namespace XuGap.Sprint01
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable {n : ℕ} [NeZero n] {β : ℝ} {U : Config n}

def Linearized (U : Config n) (V : Ket (Slot n)) : Prop :=
  ∀ z a, V (remove z a) = V (raw (z ᵥ* (charge * overlap U)) a) +
    original U (raw (z ᵥ* (charge * (1-overlap U))) a)

theorem dotLinearized (ha : gaugeDensity β U ≠ 0) : Linearized U (dotKet U) := by
  intro z a
  have eq (m : ℝ) : fieldKet U m (remove z a) =
      fieldKet U m (raw (z ᵥ* (charge * overlap U)) a) +
      (m:ℂ) * fieldKet U m (raw (z ᵥ* (charge * (1-overlap U))) a) := by
    have hs (A : Op n) : z ᵥ* ((m:ℂ) • A) = (m:ℂ) • (z ᵥ* A) := by
      funext j
      simp only [Matrix.vecMul, Matrix.smul_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [← field_contract ha, massAffine, Matrix.vecMul_add, hs,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      smul_eq_mul]
  have h := ketDerivative U (remove z a)
  simp_rw [eq] at h
  have hm : HasDerivAt (fun m : ℝ => (m:ℂ)) 1 0 :=
    realAxis
  have hd := (ketDerivative U (raw (z ᵥ* (charge * overlap U)) a)).add
    (hm.mul (ketDerivative U (raw (z ᵥ* (charge * (1-overlap U))) a)))
  simpa only [Complex.ofReal_zero, one_mul, zero_mul, add_zero, original, masslessTuning]
    using h.unique hd

theorem shiftedGenerator (ha : gaugeDensity β U ≠ 0) (f : Test (Slot n)) :
    slotX n f (massGenerator n (original U)) =
      originalColumn n (f ᵥ* (1-overlap U)) (massGenerator n (original U)) -
        originalColumn n (f ᵥ* (1-overlap U)) (original U) := by
  have h : slotX n f (original U) =
      originalColumn n (f ᵥ* (1-overlap U)) (original U) := by
    apply LinearMap.ext
    intro a
    rw [slotX_apply, column_apply, original_centered ha]
  rw [← Module.End.mul_apply, xGenerator, LinearMap.add_apply, Module.End.mul_apply,
    LinearMap.smul_apply, h, ← Module.End.mul_apply (originalColumn n _),
    columnGenerator, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply]
  module

theorem generatorLinearized (ha : gaugeDensity β U ≠ 0) :
    Linearized U (massGenerator n (original U)) := by
  intro z a
  have h := DFunLike.congr_fun (shiftedGenerator ha (z ᵥ* charge)) a
  rw [slotX_apply, centered_apply, Matrix.vecMul_vecMul, charge_square, Matrix.vecMul_neg,
    Matrix.vecMul_one, map_neg, LinearMap.neg_apply, map_add, map_neg, LinearMap.sub_apply,
    column_apply, column_apply, Matrix.vecMul_vecMul] at h
  have he : z ᵥ* (charge * (1-overlap U)) = z ᵥ* charge - z ᵥ* (charge * overlap U) := by
    rw [mul_sub, mul_one, Matrix.vecMul_sub]
  have h' : ∀ V : Ket (Slot n), V (raw (z ᵥ* (charge * (1-overlap U))) a) =
      V (raw (z ᵥ* charge) a) - V (raw (z ᵥ* (charge * overlap U)) a) := by
    intro V
    rw [he, map_sub, LinearMap.sub_apply, map_sub]
  rw [h' (massGenerator n (original U))] at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination h

theorem ketIdentification (e : Even n) (ha : gaugeDensity β U ≠ 0) :
    dotKet U = massGenerator n (original U) := by
  apply sub_eq_zero.mp
  apply volume_vanish
  · intro z
    refine ⟨-(z ᵥ* (charge * overlap U)), fun a => ?_⟩
    rw [LinearMap.sub_apply, dotLinearized ha z a, generatorLinearized ha z a,
      map_neg, LinearMap.neg_apply, map_neg, neg_neg, LinearMap.sub_apply]
    abel
  · rw [LinearMap.sub_apply, topDerivative U e, generatorTop, sub_zero]

theorem orderedDerivative (e : Even n) (ha : gaugeDensity β U ≠ 0)
    {k : ℕ} (f : Fin k → Test (Slot n)) :
    HasDerivAt (fun m => fieldWord U m k f)
      (Complex.I^k * fockForm (reference n)
        (actWord (originalColumn n) (List.ofFn f) (massGenerator n (original U)))) 0 := by
  have hd := ketDerivative U (blade f)
  simp_rw [field_read, ketIdentification e ha, raw_ordered e] at hd
  exact hd

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.Linearized
#print axioms XuGap.Sprint01.dotLinearized
#print axioms XuGap.Sprint01.shiftedGenerator
#print axioms XuGap.Sprint01.generatorLinearized
#print axioms XuGap.Sprint01.ketIdentification
#print axioms XuGap.Sprint01.orderedDerivative
