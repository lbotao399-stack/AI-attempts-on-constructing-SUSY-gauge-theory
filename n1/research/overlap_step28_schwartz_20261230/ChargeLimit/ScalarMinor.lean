import ChargeLimit.ScalarProduct
import ChargeLimit.ScalarTruncate
import ChargeLimit.MassIntegral

/-! Replace the continuum of massive comparison prices by fixed
scalar insertions at zero mass before integrating over links. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

variable {N : ℕ+} {A : FieldOp N} {cut : Lattice N} {V : GaugeField N}

open Minor (Cover)
variable {b : ℝ} {Y : Grassmann N}

def Priced (q : ℕ) (Y : Grassmann N) (b : ℝ) : Prop :=
  ∀ t ∈ Set.Ioc (0:ℝ) 1, Cover Y (((t⁻¹)^2)^q * b) t⁻¹

theorem power_bound (cut : Lattice N) (h : Regular V)
    (hb : 0 ≤ b) (hy : Priced q Y b) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    x^q * ‖Minor.value (matrix cut V) Y‖ ≤ (source cut V).eval x * b := by
  let t := Real.sqrt x
  have ht : 0 < t := Real.sqrt_pos.mpr hx.1
  have hl : t ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hx.2⟩
  have e : t^2 = x := Real.sq_sqrt hx.1.le
  have hr : ‖Minor.value (matrix cut V) Y‖ ≤
      ‖gluinoIntegral cut V (t^2) 0‖ * (((t⁻¹)^2)^q*b) :=
    MassBound.compare_reading cut V h ht hl (hy t ⟨ht,hl⟩)
  rw [inv_pow,e] at hr
  refine (mul_le_mul_of_nonneg_left hr (pow_nonneg hx.1.le q)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (dominates cut h hx) hb)
  rw [inv_pow,mul_left_comm (x^q),← mul_assoc (x^q),mul_inv_cancel₀ (pow_pos hx.1 q).ne',one_mul]

theorem fixed (cut : Lattice N) (h : Regular V) (hb : 0 ≤ b) (hy : Priced q Y b) :
    ‖Minor.value (matrix cut V) Y‖ ≤ cap q * low (source cut V) 1 (q+2) * b :=
  (balanced cut h).priced hb (fun _ hx => power_bound cut h hb hy hx)

end ChargeLimit.ScalarMass
