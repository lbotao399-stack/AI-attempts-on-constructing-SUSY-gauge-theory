import Su2Schur.Auxiliary

/-! Two integration-by-parts equations give the full source recursion. No division by the unlifted partition function occurs. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open CliffordAlgebra
variable {n l : ℕ}


variable (D : Op l) (J : Matrix (Slot n) (Slot l) ℂ)

/-- The fine block at fixed coarse field, in charge units. -/
def augmented := D + Jᵀ * precision n * J

/-- The coarse-to-fine mean in the completed square. -/
def response := (augmented D J)⁻¹ * (Jᵀ * precision n)

/-- The full skew coarse coefficient. -/
def reduced := precision n - precision n * J * response D J

theorem augmented_skew (hd : Dᵀ = -D) :
    (augmented D J)ᵀ = -augmented D J := by
  rw [augmented,Matrix.transpose_add,hd,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,skew_precision,Matrix.neg_mul,Matrix.mul_neg,← Matrix.mul_assoc,neg_add]

theorem inverse_skew {A : Op l} (ha : Aᵀ = -A) : (A⁻¹)ᵀ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · rw [Matrix.transpose_nonsing_inv,ha]
    exact Matrix.inv_eq_left_inv (by rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.nonsing_inv_mul _ h])
  rw [Matrix.nonsing_inv_apply_not_isUnit _ h,Matrix.transpose_zero,neg_zero]

theorem reduced_skew (hd : Dᵀ = -D) :
    (reduced D J)ᵀ = -reduced D J := by
  have hs := inverse_skew (augmented_skew D J hd)
  simp only [reduced,response,Matrix.transpose_sub,Matrix.transpose_mul,skew_precision,
    Matrix.transpose_transpose,hs,Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_assoc,neg_sub_neg,neg_sub]

variable [NeZero l]

def joint (p : Bra (Slot n)) (q : Bra (Slot l)) :=
  ordered D (pull J (1/3) p * q)

theorem coarse_parts (z : Test (Slot n)) (p : Bra (Slot n)) (q : Bra (Slot l)) :
    joint D J (gen (z ᵥ* precision n) * p) q =
    joint D J (involute p) (gen (z ᵥ* precision n ᵥ* J) * q) -
    joint D J (contractLeft (Occupied.pairing z) p) q := by
  unfold joint
  rw [push_precision,sub_mul,map_sub,← pull_grade,← mul_assoc (involute _),last_letter,
    involute_involute]

theorem fine_parts (hd : Dᵀ = -D) (v : Test (Slot l)) (p : Bra (Slot n)) (q : Bra (Slot l)) :
    joint D J p (gen (v ᵥ* D) * q) =
      -joint D J (contractLeft (Occupied.pairing (v ᵥ* Jᵀ)) (involute p)) q -
       joint D J p (contractLeft (Occupied.pairing v) q) := by
  unfold joint
  rw [← mul_assoc,last_letter,pull_grade,mul_assoc,integrate_by_parts D hd,
    delete_product,push_derivative,pull_grade,involute_involute,map_add,neg_add,sub_eq_add_neg]

theorem complete (hd : Dᵀ = -D) (v : Test (Slot l)) (p : Bra (Slot n)) (q : Bra (Slot l)) :
    joint D J p (gen (v ᵥ* augmented D J) * q) =
      joint D J (p * gen (v ᵥ* Jᵀ ᵥ* precision n)) q -
      joint D J p (contractLeft (Occupied.pairing v) q) := by
  have hc := coarse_parts D J (v ᵥ* Jᵀ) (involute p) q
  rw [involute_involute] at hc
  have hg : gen (v ᵥ* augmented D J) =
      gen (v ᵥ* D) + gen (v ᵥ* Jᵀ ᵥ* precision n ᵥ* J) := by
    rw [augmented,Matrix.vecMul_add,Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,Matrix.mul_assoc,gen,map_add]
    rfl
  rw [hg,add_mul,last_letter,hc,show ∀ a b, joint D J p (a+b) = joint D J p a + joint D J p b by
    intros; rw [joint,joint,joint,mul_add,map_add],fine_parts D J hd]
  ring

theorem source_step (hd : Dᵀ = -D) (ha : IsUnit (augmented D J))
    (u : Test (Slot l)) (p : Bra (Slot n)) (q : Bra (Slot l)) :
    joint D J p (gen u * q) =
      joint D J (p * gen (u ᵥ* response D J)) q -
      joint D J p (contractLeft (Occupied.pairing (u ᵥ* (augmented D J)⁻¹)) q) := by
  have h := complete D J hd (u ᵥ* (augmented D J)⁻¹) p q
  rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp ha),
    Matrix.vecMul_one,Matrix.vecMul_vecMul,Matrix.vecMul_vecMul] at h
  exact h

end XuGap.Su2Construction.Schur
end
