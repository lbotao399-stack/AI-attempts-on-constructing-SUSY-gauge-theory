import ExactContacts.GaugeOverlap
import ExactContacts.SpectralPair

/-!
# Covariance of the exact kernel projector, with no gap assumption
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Matrix
omit [NeZero n] in
section
variable (g : Site n → SU2) (D : Op n)

theorem gaugeConj_unmove (H : Op n) : gaugeConj g (gaugeConj g⁻¹ H) = H := by
  simpa only [gaugeConj_apply,gauge_inverse,star_star] using gauge_cancel g⁻¹ H

theorem zero_columns {H : Op n} (z : D*H = 0) :
    zeroProjection D * H = H := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec]
  apply projection_fixes
  rw [Matrix.mulVec_mulVec,z,Matrix.zero_mulVec]

theorem gaugeConj_projection : zeroProjection (gaugeConj g D) = gaugeConj g (zeroProjection D) := by
  have a := zero_columns (gaugeConj g D) (H:=gaugeConj g (zeroProjection D)) (by
    rw [← gaugeConj_mul,kills,map_zero])
  have b := zero_columns D (H:=gaugeConj g⁻¹ (zeroProjection (gaugeConj g D))) (by
    apply (gaugeConj g).injective
    rw [gaugeConj_mul,gaugeConj_unmove,kills,map_zero])
  apply_fun gaugeConj g at b
  rw [gaugeConj_mul,gaugeConj_unmove] at b
  have e := congrArg star a
  have f (H : Op n) : star (zeroProjection H) = zeroProjection H := projection_star H
  rw [Matrix.star_mul,← gaugeConj_star,f,f] at e
  exact b.symm.trans e

theorem gaugeConj_trace : (gaugeConj g D).trace = D.trace := by
  rw [gaugeConj_apply,Matrix.trace_mul_comm,← mul_assoc,gauge_left,one_mul]

theorem gaugeConj_nullity : nullity (gaugeConj g D) = nullity D := by
  have e := projection_trace (gaugeConj g D)
  rw [gaugeConj_projection,gaugeConj_trace,projection_trace] at e
  exact_mod_cast e.symm

theorem four_projection_iff : FourPositive D ↔ nullity D = 4 ∧ chir * zeroProjection D = zeroProjection D := by
  apply and_congr_right
  intro _
  constructor
  · intro v
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec]
    apply v
    rw [Matrix.mulVec_mulVec,kills,Matrix.zero_mulVec]
  intro a z h
  rw [← projection_fixes h,Matrix.mulVec_mulVec,a]

theorem gaugeConj_four : FourPositive (gaugeConj g D) ↔ FourPositive D := by
  rw [four_projection_iff,four_projection_iff,gaugeConj_nullity,gaugeConj_projection]
  rw [show chir * gaugeConj g (zeroProjection D) = gaugeConj g (chir * zeroProjection D) by
    rw [gaugeConj_mul,chir,gaugeConj_lift]]
  rw [(gaugeConj g).injective.eq_iff]

theorem gaugeConj_mass : unitMass (gaugeConj g D) = unitMass D := by
  unfold unitMass
  by_cases h : FourPositive D
  · rw [if_pos ((gaugeConj_four g D).mpr h),if_pos h,complement,complement,
      gaugeConj_projection,← map_add,magnitude,magnitude,gaugeConj_det]
  rw [if_neg (mt (gaugeConj_four g D).mp h),if_neg h]

end

end ExactContacts.Marked
