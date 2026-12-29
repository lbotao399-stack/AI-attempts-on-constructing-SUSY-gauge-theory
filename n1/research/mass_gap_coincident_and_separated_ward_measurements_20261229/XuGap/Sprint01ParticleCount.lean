import XuGap.FilledLine
import XuGap.Sprint01MassCommutator

/-!
# The original number operator and the integer selection rule

A filled line is an eigenvector of the physical particle count. No
nonsingular overlap, division by a vacuum coefficient or special
choice of paired basis is needed.
-/
noncomputable section
namespace XuGap.Sprint01
open Finset
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable {n : ℕ}

def countOp (n : ℕ) : Mode (Slot n) :=
  ∑ i : Slot n, create n (unitRow i) * destroy n (unitRow i)

theorem coordinateSum (L : Column (Slot n)) (z : Test (Slot n)) :
    ∑ i, z i • L (unitRow i) = L z := by
  have he := congrArg L (unitExpansion z)
  simp only [map_sum, map_smul] at he
  simpa only [unitRow, dotProduct_single, mul_one] using he

theorem countTransfer (P : Op n) :
    ∑ i : Slot n, create n (unitRow i) * destroy n (unitRow i ᵥ* P) =
    ∑ j : Slot n, create n (unitRow j ᵥ* Pᵀ) * destroy n (unitRow j) := by
  calc
    _ = ∑ i : Slot n, ∑ j : Slot n, P i j • (create n (unitRow i) * destroy n (unitRow j)) := by
      apply sum_congr rfl
      intro i _
      rw [← coordinateSum (destroy n) (unitRow i ᵥ* P), Finset.mul_sum]
      simp only [unitRow, Matrix.single_one_vecMul, mul_smul_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← coordinateSum (create n) (unitRow j ᵥ* Pᵀ), Finset.sum_mul]
      simp only [unitRow, Matrix.single_one_vecMul, Matrix.transpose_apply, smul_mul_assoc]

theorem countFilled {P : Op n} {V : Ket (Slot n)} (hf : Filled P V) :
    countOp n V = P.trace • V := by
  have hd (f : Test (Slot n)) : destroy n f V = destroy n (f ᵥ* P) V := by
    have h := hf.empty f
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, map_sub, LinearMap.sub_apply] at h
    exact sub_eq_zero.mp h
  calc
    _ = (∑ i : Slot n, create n (unitRow i) * destroy n (unitRow i ᵥ* P)) V := by
      simp only [countOp, LinearMap.sum_apply, Module.End.mul_apply]
      apply sum_congr rfl
      intro i _
      rw [← hd]
    _ = _ := by
      rw [countTransfer, LinearMap.sum_apply, Matrix.trace, sum_smul]
      apply sum_congr rfl
      intro j _
      have hh := DFunLike.congr_fun (particle_car.mixed (unitRow j) (unitRow j ᵥ* Pᵀ)) V
      rw [LinearMap.add_apply, Module.End.mul_apply, hf.full, map_zero, zero_add,
        LinearMap.smul_apply, Module.End.one_apply] at hh
      rw [hh]
      simp only [unitRow, Matrix.single_one_vecMul, dotProduct_single, mul_one,
        Matrix.transpose_apply, Matrix.diag_apply]

theorem shiftCreate {R : Type} [Ring R] [Algebra ℂ R] (c d f : R) (z : ℂ)
    (h : d * f + f * d = z • (1:R)) (g : f * c + c * f = 0) :
    c * d * f - f * (c * d) = z • c := by
  rw [mul_assoc, eq_sub_of_add_eq h, mul_sub, Algebra.mul_smul_comm, mul_one,
    ← mul_assoc, ← mul_assoc, eq_neg_of_add_eq_zero_left g, neg_mul]
  abel

theorem shiftDestroy {R : Type} [Ring R] [Algebra ℂ R] (c d f : R) (z : ℂ)
    (h : f * c + c * f = z • (1:R)) (g : f * d + d * f = 0) :
    c * d * f - f * (c * d) = -(z • d) := by
  rw [← mul_assoc f, eq_sub_of_add_eq h, sub_mul, Algebra.smul_mul_assoc,
    one_mul, mul_assoc, mul_assoc, eq_neg_of_add_eq_zero_left g, mul_neg]
  abel

theorem countCreate (f : Test (Slot n)) :
    countOp n * create n f - create n f * countOp n = create n f := by
  refine Eq.trans ?_ (coordinateSum (create n) f)
  rw [countOp, sum_mul, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h := particle_car.mixed (unitRow i) f
  rw [show f ⬝ᵥ unitRow i = f i by rw [unitRow, dotProduct_single, mul_one]] at h
  exact shiftCreate _ _ _ _ h (particle_car.second f (unitRow i))

theorem countDestroy (f : Test (Slot n)) :
    countOp n * destroy n f - destroy n f * countOp n = -destroy n f := by
  calc
    _ = ∑ i, -(f i • destroy n (unitRow i)) := by
      rw [countOp, sum_mul, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      have h := particle_car.mixed f (unitRow i)
      rw [dotProduct_comm, show f ⬝ᵥ unitRow i = f i by rw [unitRow, dotProduct_single, mul_one]] at h
      exact shiftDestroy _ _ _ _ h (particle_car.first f (unitRow i))
    _ = _ := by rw [sum_neg_distrib, coordinateSum]

variable [NeZero n]

theorem countAdjoint (V W : Ket (Slot n)) :
    fockForm V (countOp n W) = conj (fockForm W (countOp n V)) := by
  simp only [countOp, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
  apply sum_congr rfl
  intro i _
  rw [← individual_adjoint, ← individual_adjoint, fock_conj]

theorem referenceCount (e : Even n) (V : Ket (Slot n)) :
    fockForm (reference n) (countOp n V) =
      (posChir n).trace * fockForm (reference n) V := by
  have ht : conj (posChir n).trace = (posChir n).trace := by
    have hh := congrArg Matrix.trace (pos_quat (n := n)).adjoint
    simpa [Matrix.star_eq_conjTranspose] using hh
  rw [countAdjoint, countFilled (reference_filled e), map_smul, smul_eq_mul,
    map_mul, ht, fock_conj]

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.countOp
#print axioms XuGap.Sprint01.coordinateSum
#print axioms XuGap.Sprint01.countTransfer
#print axioms XuGap.Sprint01.countFilled
#print axioms XuGap.Sprint01.shiftCreate
#print axioms XuGap.Sprint01.shiftDestroy
#print axioms XuGap.Sprint01.countCreate
#print axioms XuGap.Sprint01.countDestroy
#print axioms XuGap.Sprint01.countAdjoint
#print axioms XuGap.Sprint01.referenceCount
