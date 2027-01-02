import SigmaMass
import ShearPair
import PhysicalReading

/-! # The two-point shear, with the contact coefficient in the given orientation

Only the final passage from the Berezin integral to the Fock amplitude
needs regularity. The shear identity itself holds at every gauge field.
-/
namespace Paper.Occupied
open Matrix
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

theorem fiber_pair_berezin (p q : Component N) :
    fiber cut U (gen p * gen q) =
      body (partialIntegral (subst first (gaussianOn (-onSpin (N:=N) chargeConj)))) *
        (berezin (gaussian (onSpin chargeConj * overlap cut U) * (gen p * gen q)) +
         onSpin chargeConj q p * berezin (gaussian (onSpin chargeConj * overlap cut U))) := by
  let B := onSpin chargeConj * overlap cut U
  let A := -onSpin (N:=N) chargeConj
  have h (r : Component N) : subst shear (subst first (gen r)) =
      gen (Sum.inl r) + gen (Sum.inr r) := shear_gluino r
  have e : gen (Sum.inr p) * gen (Sum.inr q) = subst second (gen p * gen q) := by
    rw [map_mul]
    exact congrArg₂ (· * ·) (second_gluino p).symm (second_gluino q).symm
  have h1 := second_integral A B 1
  rw [map_one,mul_one,mul_one] at h1
  rw [fiber_apply,← berezin_change (shear_kernel cut U) shear_det,
    map_mul (subst first),map_mul (subst shear),h,h,pair_average charge_transpose field_square,
    e,second_integral,h1]
  rw [mul_add,mul_left_comm (onSpin chargeConj q p)]
  rfl

theorem physical_pair_contact (hu : Regular U) (p q : Component N) :
    fiber cut U (gen p * gen q) / sigmaConstant N =
      amplitude cut U (gen p * gen q) + onSpin chargeConj q p * amplitude cut U 1 := by
  have h1 := physical_reading cut U hu 1
  rw [mul_one] at h1
  rw [div_eq_iff sigmaConstant_ne,fiber_pair_berezin,← physical_reading cut U hu,← h1,
    sigmaConstant]
  ring

theorem physical_pair (hu : Regular U) (p q : Component N) (hpq : p.1 ≠ q.1) :
    fiber cut U (gen p * gen q) / sigmaConstant N = amplitude cut U (gen p * gen q) := by
  have hz : onSpin chargeConj q p = 0 := by simp [onSpin,Ne.symm hpq]
  rw [physical_pair_contact cut U hu,hz,zero_mul,add_zero]

end
end Paper.Occupied
