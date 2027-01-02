import ExactContacts.DeflatedChirality

/-!
# One-chirality determinants depend only on compression to exact zero modes
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Matrix
omit [NeZero n] in
section

variable {D H : Op n}

def oneSided (D H : Op n) := D + H * (1-D)

theorem no_bubble (g : GW D chir) (w : Balanced D)
    (a : chir * H = H) (b : H * chir = H) :
    H * reducedLine D * H = 0 := by
  have f := congrArg (fun X => H * X * H) (reduced_flip g w)
  dsimp only at f
  rw [←mul_assoc,b,mul_neg,neg_mul,mul_assoc,mul_assoc,mul_assoc,a] at f
  rw [mul_assoc]
  ext i j
  have k := congrFun (congrFun f i) j
  rw [Matrix.neg_apply] at k
  rw [Matrix.zero_apply]
  linear_combination k/2

theorem no_loop (g : GW D chir) (w : Balanced D)
    (a : chir * H = H) (b : H * chir = H) :
    (1 + H * reducedLine D).det = 1 := by
  have f := congrArg (fun X => H * X) (reduced_flip g w)
  dsimp only at f
  rw [←mul_assoc,b,mul_neg,←mul_assoc] at f
  let T : Op n := (1/2 : ℂ) • (1+chir)
  have e : T * H = H := by
    unfold T
    rw [Matrix.smul_mul,add_mul,one_mul,a]
    module
  have h : H * reducedLine D * T = 0 := by
    unfold T
    rw [Matrix.mul_smul,mul_add,mul_one,eq_neg_iff_add_eq_zero.mp f,smul_zero]
  have v := Matrix.det_one_add_mul_comm T (H * reducedLine D)
  rwa [←mul_assoc,e,h,add_zero,Matrix.det_one] at v

theorem chiral_factor (g : GW D chir) (w : Balanced D)
    (a : chir * H = H) (b : H * chir = H) :
    oneSided D H =
      (1 + H * reducedLine D) * (1 + (H-1) * zeroProjection D) * (D + zeroProjection D) := by
  have t : (1 + (H-1) * zeroProjection D) * (D + zeroProjection D) =
      D + H * zeroProjection D := by
    rw [add_mul,one_mul,mul_assoc,mul_add,kills_left w,projection_sq,zero_add]
    noncomm_ring
  rw [mul_assoc,t,add_mul,one_mul,mul_add,←mul_assoc _ H,no_bubble g w a b,
    zero_mul,add_zero,mul_assoc,reduced_right w,oneSided]
  noncomm_ring

theorem chiral_det (g : GW D chir) (w : Balanced D)
    (a : chir * H = H) (b : H * chir = H) :
    (oneSided D H).det = (dual D * H * frame D).det * (D+zeroProjection D).det := by
  rw [chiral_factor g w a b,Matrix.det_mul,Matrix.det_mul,no_loop g w a b,one_mul]
  congr 1
  rw [zeroProjection,←Matrix.mul_assoc,Matrix.det_one_add_mul_comm,←Matrix.mul_assoc,
    Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,dual_frame,add_sub_cancel]
end

end ExactContacts.Marked
