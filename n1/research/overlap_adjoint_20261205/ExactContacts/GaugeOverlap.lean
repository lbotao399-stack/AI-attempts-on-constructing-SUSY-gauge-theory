import ExactContacts.GaugeMatrix

/-!
# Covariance of the true magnetic overlap, including its infinite sign series
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable (g : Site n → SU2) (A : Config n)

omit [NeZero n] in
theorem gauge_cancel (H : Op n) :
    star (gaugeMatrix g) * (gaugeMatrix g * H * star (gaugeMatrix g)) * gaugeMatrix g = H := by
  rw [← mul_assoc,← mul_assoc,gauge_left,one_mul,mul_assoc,gauge_left,mul_one]

def gaugeConj (g : Site n → SU2) : Op n ≃L[ℂ] Op n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun H => gaugeMatrix g * H * star (gaugeMatrix g)
      map_add' := fun _ _ => by rw [mul_add,add_mul]
      map_smul' := fun _ _ => by rw [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]
      invFun := fun H => star (gaugeMatrix g) * H * gaugeMatrix g
      left_inv := gauge_cancel g
      right_inv := fun H => by simpa only [gauge_inverse,star_star] using gauge_cancel g⁻¹ H }

omit [NeZero n] in
section
theorem gaugeConj_apply (H : Op n) :
    gaugeConj g H = gaugeMatrix g * H * star (gaugeMatrix g) := rfl

theorem gaugeConj_one : gaugeConj g 1 = 1 := by
  rw [gaugeConj_apply,mul_one,gauge_right]

theorem gaugeConj_mul (H K : Op n) : gaugeConj g (H*K) = gaugeConj g H * gaugeConj g K := by
  simp only [gaugeConj_apply,mul_assoc,← mul_assoc (star (gaugeMatrix g)) (gaugeMatrix g),
    gauge_left,one_mul]

theorem gaugeConj_star (H : Op n) : gaugeConj g (star H) = star (gaugeConj g H) := by
  rw [gaugeConj_apply,gaugeConj_apply,star_mul,star_mul,star_star,mul_assoc]

theorem gaugeConj_lift (S : SpinM) : gaugeConj g (liftSpin S) = liftSpin S := by
  rw [gaugeConj_apply,← gauge_spin,mul_assoc,gauge_right,mul_one]

theorem gaugeConj_pow (H : Op n) (k : ℕ) : gaugeConj g (H^k) = (gaugeConj g H)^k := by
  induction k with
  | zero => simp [gaugeConj_one]
  | succ k h => rw [pow_succ,gaugeConj_mul,h,pow_succ]

theorem gaugeConj_det (H : Op n) : (gaugeConj g H).det = H.det := by
  rw [gaugeConj_apply,Matrix.det_mul,Matrix.det_mul,mul_comm _ H.det,mul_assoc,
    ← Matrix.det_mul,gauge_right,Matrix.det_one,mul_one]

theorem gaugeConj_sign (H : Op n) : gaugeConj g (polarity H) = polarity (gaugeConj g H) := by
  unfold polarity
  rw [gaugeConj_mul,map_smul,ContinuousLinearEquiv.map_tsum]
  simp only [map_smul,gaugeConj_pow,slack,map_sub,gaugeConj_one]

end

theorem gaugeConj_wilson : gaugeConj g (Magnetic.wilsonH A) = Magnetic.wilsonH (gaugeMove g A) := by
  have p (i) : gaugeConj g (Magnetic.shift A i) = Magnetic.shift (gaugeMove g A) i :=
    (gauge_shift _ _ _).symm
  simp only [Magnetic.wilsonH,Magnetic.wilsonLap,Magnetic.wilsonDiff,chir,gaugeConj_mul,
    gaugeConj_lift,map_add,map_sub,map_neg,map_smul,map_sum,gaugeConj_one,gaugeConj_star,p]

theorem gaugeConj_overlap : gaugeConj g (Magnetic.overlap A) = Magnetic.overlap (gaugeMove g A) := by
  simp only [Magnetic.overlap,chir,gaugeConj_mul,gaugeConj_lift,map_add,map_smul,
    gaugeConj_one,gaugeConj_sign,gaugeConj_wilson]

end ExactContacts.Marked
