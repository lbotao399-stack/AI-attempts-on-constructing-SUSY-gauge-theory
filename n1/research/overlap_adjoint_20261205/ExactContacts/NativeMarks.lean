import ExactContacts.NativeGauge
import ExactContacts.Pullback
import BareWeights

/-!
# A magnetic Fock reading in the original Gaussian

The repeated point-colour is exceptional. Its joint four-row
coefficient is zero. Its ordinary product has a contact equal to
minus the vacuum and twice the negative single marked insertion.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem same_mark (p : Point n) :
    mark p * mark p = -(mark p + mark p + 1) := by
  have a : slot (first p) * slot (first p) = 0 :=
    ExteriorAlgebra.ι_sq_zero (unitRow _)
  have b : slot (second p) * slot (first p) * (slot (second p) * slot (first p)) = 0 := by
    rw [mul_assoc,← mul_assoc (slot (first p)),slot_skew (second p) (first p),
      neg_mul,mul_assoc,a,mul_zero,neg_zero,mul_zero]
  rw [mark,sub_mul,mul_sub,b,mul_one,one_mul]
  abel

variable {U : Config n} {β : ℝ} (e : Even n) (h : twistedGauge β U ≠ 0)
include e h

theorem coefficient (p q : Point n) :
    ⟪plusKet n,singleMass p (singleMass q (fineKet U))⟫_ℂ =
      if p = q then 0 else gaussian (charge * Magnetic.overlap U) (mark p * mark q) := by
  rw [four_coefficient e h,physical_rows,magneticGaussian,overlap_eq]
  split
  next a => subst q; exact joint_diagonal e _ _
  next a => exact joint_marks e _ a

theorem response (c : ℝ) (f g : (Fin 4 → ℝ) → ℝ)
    (s : ∀ x : Site n, f (unitSite x) * g (unitSite x) = 0) :
    barePair (plusKet n) (fineKet U) (fun x => f (unitSite x)) (fun x => g (unitSite x)) c =
      (c:ℂ)^2 * gaussian (charge * Magnetic.overlap U) (periodWord f * periodWord g) := by
  rw [barePair,expand_period]
  refine congrArg ((c:ℂ)^2 * ·) (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
  rw [coefficient e h,unit_site,unit_site]
  split
  next a => subst q; rw [← Complex.ofReal_mul,s,Complex.ofReal_zero,zero_mul,zero_mul]
  rfl

end ExactContacts.Marked
