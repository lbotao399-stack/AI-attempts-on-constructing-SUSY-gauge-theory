import XuGap.SeaMarked
import XuGap.CrossedKernel

/-!
# Swapping the two ends within a single spectral level

The transpose for the physical skew form contains no conjugation. In
particular the cheaper evolved-row bound applies at either endpoint.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sea

variable {n : ℕ}

theorem skew_kernel {A : Op n} (ht : Aᵀ * charge = charge * A) :
    (A * -charge)ᵀ = -(A * -charge) := by
  rw [Matrix.transpose_mul,Matrix.transpose_neg,charge_transpose,neg_neg,dual_move ht,
    neg_mul,neg_neg]

theorem skew_at {P G : Op n} (hp : Pᵀ * charge = charge * P) (hg : Gᵀ * charge = charge * G)
    (hc : P * G = G * P) : (P * G * -charge)ᵀ = -(P * G * -charge) := by
  apply skew_kernel
  rw [Matrix.transpose_mul,mul_assoc,hp,← mul_assoc,hg,mul_assoc,← hc]

variable [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (H : Heights (square U)) (hm : 0 < m) (u v : Slot n → ℂ)

include ha

theorem mass_transpose (m : ℝ) :
    (massive U m)ᵀ * charge = charge * massive U m := by
  rw [massive,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,
    Matrix.transpose_one,add_mul,mul_add,Algebra.smul_mul_assoc,Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm,Algebra.mul_smul_comm,one_mul,mul_one,move_charge ha]

theorem entry_skew (G : Op n) (hg : Gᵀ * charge = charge * G)
    (hc : ∀ x, H.P x * G = G * H.P x) (x : ℝ) :
    entry U H u v G x = -entry U H v u G x := by
  simp only [entry,slice,dualRow,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]
  exact skew_tests (skew_at (fibre_charge U ha H x) hg (hc x)) u v

include hm

theorem green_transpose :
    (green U m)ᵀ * charge = charge * green U m := by
  have hz := massive_unit β U m ha hm
  have ht : IsUnit (massive U m)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose,← Matrix.isUnit_iff_isUnit_det]
    exact hz
  apply ht.mul_left_cancel
  rw [← mul_assoc,← Matrix.transpose_mul,green_right U ha hm,
    Matrix.transpose_sub,Matrix.transpose_one,sub_mul,one_mul,move_charge ha,
    ← mul_assoc,mass_transpose U ha,mul_assoc,green_left U ha hm,mul_sub,mul_one]

theorem marked_skew (fine : Bool) (x : ℝ) :
    marked U H u v m fine x = -marked U H v u m fine x := by
  have h := entry_skew U ha H u v _ (green_transpose U ha hm) (fibre_green U ha H hm) x
  have c := entry_skew U ha H u v 1 (by rw [Matrix.transpose_one,one_mul,mul_one])
    (fun _ => by rw [one_mul,mul_one]) x
  cases fine <;> simp only [marked,h,c,Bool.false_eq_true,if_false,if_true,mul_neg] <;> abel

#print axioms XuGap.Measured.Sea.skew_kernel
#print axioms XuGap.Measured.Sea.skew_at
#print axioms XuGap.Measured.Sea.mass_transpose
#print axioms XuGap.Measured.Sea.entry_skew
#print axioms XuGap.Measured.Sea.green_transpose
#print axioms XuGap.Measured.Sea.marked_skew

end XuGap.Measured.Sea
