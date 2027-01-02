import ExactContacts.GaugeProjection
import ExactContacts.MassOrder
import ExactContacts.Magnetic

/-!
# Anticommutation off the full massless kernel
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

theorem kernel_chir (g : GW D chir) :
    zeroProjection D * chir = chir * zeroProjection D := by
  have e := congrArg (· * zeroProjection D) g.flip
  simp only [mul_assoc,sub_mul,one_mul,kills,sub_zero,neg_mul,mul_zero,neg_zero] at e
  have t := zero_columns D e
  have v := congrArg star t
  have b : star (zeroProjection D) = zeroProjection D := projection_star _
  simp only [Matrix.star_mul,b,chir_star,mul_assoc] at v
  exact v.symm.trans t

theorem deflated_flip (g : GW D chir) (b : Balanced D) :
    (D+zeroProjection D) * chir * (1-(D+zeroProjection D)) =
      -((1-(D+zeroProjection D)) * chir * (D+zeroProjection D)) := by
  have a : D * chir * zeroProjection D = 0 := by
    rw [mul_assoc,←kernel_chir g,←mul_assoc,kills,zero_mul]
  have t : zeroProjection D * chir * D = 0 := by
    rw [kernel_chir g,mul_assoc]
    rw [kills_left b,mul_zero]
  have c : zeroProjection D * chir * zeroProjection D = zeroProjection D * chir := by
    rw [kernel_chir g,mul_assoc,projection_sq]
  have h := g.flip
  simp only [mul_sub,sub_mul,mul_add,add_mul,mul_one,one_mul,a,t,c] at h ⊢
  rw [kernel_chir g] at *
  linear_combination (norm:=noncomm_ring) h

def reducedLine (D : Op n) := (D + zeroProjection D)⁻¹ - 1

theorem reduced_flip (g : GW D chir) (w : Balanced D) :
    chir * reducedLine D = -(reducedLine D * chir) := by
  let B := D + zeroProjection D
  have e := (Matrix.isUnit_iff_isUnit_det B).mp (deflated_unit w)
  have h := congrArg (fun X => B⁻¹ * X * B⁻¹) (deflated_flip g w)
  change B⁻¹ * (B * chir * (1-B)) * B⁻¹ =
    B⁻¹ * (-((1-B) * chir * B)) * B⁻¹ at h
  rw [←mul_assoc,←mul_assoc,Matrix.nonsing_inv_mul _ e,one_mul,mul_assoc chir,
    mul_neg,neg_mul,mul_assoc (B⁻¹),mul_assoc _ B,Matrix.mul_nonsing_inv _ e,mul_one,
    ←mul_assoc (B⁻¹),sub_mul 1 B B⁻¹,mul_sub B⁻¹ 1 B,mul_one,one_mul,
    Matrix.mul_nonsing_inv _ e,Matrix.nonsing_inv_mul _ e] at h
  exact h

theorem reduced_on (w : Balanced D) :
    reducedLine D * zeroProjection D = 0 := by
  have a := (Matrix.isUnit_iff_isUnit_det _).mp (deflated_unit w)
  have e := congrArg ((D+zeroProjection D)⁻¹ * ·)
    (show (D+zeroProjection D) * zeroProjection D = zeroProjection D by
      rw [add_mul,kills,zero_add,projection_sq])
  dsimp only at e
  rw [←mul_assoc,Matrix.nonsing_inv_mul _ a,one_mul] at e
  rw [reducedLine,sub_mul,one_mul,←e,sub_self]

theorem reduced_right (w : Balanced D) :
    reducedLine D * D = 1-D-zeroProjection D := by
  have e := (Matrix.isUnit_iff_isUnit_det _).mp (deflated_unit w)
  have h : reducedLine D * (D+zeroProjection D) = 1-(D+zeroProjection D) := by
    rw [reducedLine,sub_mul,Matrix.nonsing_inv_mul _ e,one_mul]
  rwa [mul_add,reduced_on w,add_zero,← sub_sub] at h

end

end ExactContacts.Marked
