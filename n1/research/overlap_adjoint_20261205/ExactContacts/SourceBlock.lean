import ExactContacts.ChiralKernel

/-!
# A positive chiral mass with arbitrary extra diagonal slots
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

variable {k : ℕ}

def extra (l : Fin k → Slot n) : Op n :=
  (1 : Op n).submatrix id l * (1 : Op n).submatrix l id

def boosted (z : ℝ) (l : Fin k → Slot n) : Op n :=
  ((z:ℂ)^2) • (plusBlock n * (1 + extra l) * plusBlock n)

theorem boosted_left (z : ℝ) (l : Fin k → Slot n) : chir * boosted z l = boosted z l := by
  rw [boosted,Matrix.mul_smul,←mul_assoc,←mul_assoc,plus_left]

theorem boosted_right (z : ℝ) (l : Fin k → Slot n) : boosted z l * chir = boosted z l := by
  rw [boosted,Matrix.smul_mul,mul_assoc _ (plusBlock _),plus_right]

theorem extra_det (l : Fin k → Slot n) :
    (dual D * (1 + extra l) * frame D).det =
      (1 + (zeroProjection D).submatrix l l).det := by
  let A := (1 : Op n).submatrix id l
  let B := (1 : Op n).submatrix l id
  have h := Matrix.det_one_add_mul_comm (dual D * A) (B * frame D)
  have e : B * zeroProjection D * A = (zeroProjection D).submatrix l l := by
    have t := Matrix.submatrix_mul (1 : Op n) (zeroProjection D) l id id Function.bijective_id
    have u := Matrix.submatrix_mul (zeroProjection D) (1 : Op n) l id l Function.bijective_id
    rw [Matrix.one_mul,submatrix_id_id] at t
    rw [Matrix.mul_one] at u
    rw [u,t]
  change (dual D * (1 + A * B) * frame D).det = _
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,dual_frame,←Matrix.mul_assoc,
    Matrix.mul_assoc _ B,h,←Matrix.mul_assoc (B * frame D),Matrix.mul_assoc B (frame D),←zeroProjection,e]

theorem boosted_det (g : GW D chir) (w : Balanced D) (a : PureKernel D)
    (z : ℝ) (l : Fin k → Slot n) :
    (oneSided D (boosted z l)).det =
      (z:ℂ)^(2 * nullity D) * (1 + (zeroProjection D).submatrix l l).det * (D + zeroProjection D).det := by
  rw [chiral_det g w (boosted_left _ _) (boosted_right _ _),boosted,Matrix.mul_smul,
    Matrix.smul_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,pure_dual a,
    Matrix.mul_assoc _ (plusBlock n),pure_frame a,Matrix.det_smul,Fintype.card_fin,
    ←pow_mul,extra_det]

end

end ExactContacts.Marked
