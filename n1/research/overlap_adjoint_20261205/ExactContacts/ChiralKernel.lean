import ExactContacts.OneChirality
import ExactContacts.SpectralPair

/-!
# The one-sided mass vanishes on every kernel with a negative direction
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

variable {D : Op n}

def PureKernel (D : Op n) : Prop := ∀ z : Test (Slot n), D *ᵥ z = 0 → chir *ᵥ z = z

def plusBlock (n : ℕ) : Op n := (1/2 : ℂ) • (1 + chir)

theorem plus_left (n : ℕ) : chir * plusBlock n = plusBlock n := by
  rw [plusBlock,Matrix.mul_smul,mul_add,chir_sq,mul_one,add_comm]

theorem plus_right (n : ℕ) : plusBlock n * chir = plusBlock n := by
  rw [plusBlock,Matrix.smul_mul,add_mul,chir_sq,one_mul,add_comm]

theorem pure_projection (a : PureKernel D) : plusBlock n * zeroProjection D = zeroProjection D := by
  have e : chir * zeroProjection D = zeroProjection D := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec]
    apply a
    rw [mulVec_mulVec,kills,Matrix.zero_mulVec]
  rw [plusBlock,Matrix.smul_mul,add_mul,e,one_mul]
  module

theorem projection_plus (a : PureKernel D) : zeroProjection D * plusBlock n = zeroProjection D := by
  have t := congrArg star (pure_projection a)
  have p : star (zeroProjection D) = zeroProjection D := projection_star _
  have q : star (plusBlock n) = plusBlock n := by
    rw [plusBlock,star_smul,star_add,star_one,chir_star,show star (1/2:ℂ) = 1/2 by norm_num]
  rwa [Matrix.star_mul,p,q] at t

theorem pure_frame (a : PureKernel D) : plusBlock n * frame D = frame D := by
  have e := congrArg (· * frame D) (pure_projection a)
  simpa only [zeroProjection,Matrix.mul_assoc,dual_frame,Matrix.mul_one] using e

theorem pure_dual (a : PureKernel D) : dual D * plusBlock n = dual D := by
  have e := congrArg (dual D * ·) (projection_plus a)
  simpa only [zeroProjection,←Matrix.mul_assoc,dual_frame,Matrix.one_mul] using e

theorem chiral_zero (g : GW D chir) {H : Op n}
    (b : H * chir = H) (a : ¬PureKernel D) : (oneSided D H).det = 0 := by
  unfold PureKernel at a
  push_neg at a
  obtain ⟨z,u,v⟩ := a
  have t := congrArg (· *ᵥ z) g.flip
  simp only [Matrix.neg_mulVec,←mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,u,
    sub_zero,Matrix.mulVec_zero,neg_zero] at t
  have f : D *ᵥ (chir *ᵥ z - z) = 0 := by rw [mulVec_sub,t,u,sub_self]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,sub_ne_zero.mpr v,?_⟩
  rw [oneSided,Matrix.add_mulVec,f,zero_add,←mulVec_mulVec,Matrix.sub_mulVec,f,one_mulVec,
    sub_zero,mulVec_sub,mulVec_mulVec,b,sub_self]

end

end ExactContacts.Marked
