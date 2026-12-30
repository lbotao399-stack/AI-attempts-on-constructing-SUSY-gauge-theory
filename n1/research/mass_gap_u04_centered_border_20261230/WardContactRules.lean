import XuGap.WardContactInverse
import XuGap.WardContactScalar
import XuGap.ActualFilledCenteredNative948

/-!
# The contact sign after returning to the ordinary row order
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
open XuGap.ActualFilledCenteredNative948
namespace XuGap.WardContact

variable {n : ℕ}

theorem cov_eq (B : Op n) (h : Bᵀ = -B) (u v : NativeRow n) :
    cov B u v = -((u ᵥ* B) ⬝ᵥ v) := by
  rw [cov,dotProduct_comm,skew_tests h v u]

theorem fine_eq (u v : NativeRow n) : fineContact u v = cov charge u v := by
  rw [cov_eq _ charge_transpose,fineContact,dotProduct,Finset.sum_comm]
  simp only [Matrix.vecMul,dotProduct,Finset.sum_mul,Finset.sum_neg_distrib,mul_neg,neg_mul]

theorem cov_sum (B D : Op n) (u v : NativeRow n) :
    cov (B+D) u v = cov B u v + cov D u v := by
  rw [cov,Matrix.vecMul_add,dotProduct_add,cov,cov]

variable [NeZero n] (U : Config n) (m : ℝ)

theorem read_inverse (β : ℝ) (ha : gaugeDensity β U ≠ 0) (h : IsUnit (majoranaMatrix U m))
    (u : NativeRow n) (a : Bra (Slot n)) :
    fieldKet U m (raw u a) = fieldKet U m (remove (u ᵥ* (majoranaMatrix U m)⁻¹) a) := by
  have he := field_contract (m := m) ha (u ᵥ* (majoranaMatrix U m)⁻¹) a
  rwa [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h),
    Matrix.vecMul_one] at he

#print axioms XuGap.WardContact.cov_eq
#print axioms XuGap.WardContact.fine_eq
#print axioms XuGap.WardContact.cov_sum
#print axioms XuGap.WardContact.read_inverse

end XuGap.WardContact
