import SectorGap.CurrentRepair

/-!
# A lower bound from the seven rows at one measured level

The free-row error and the larger Ward defect share one allowance.
Absolute errors are taken after applying the physical factors.
The input includes neither positivity nor the size of the response.
-/

noncomputable section
open ChargeCalibration
namespace SectorGap.FiniteCell

def Measured (b : Free) (p : Frame) (w : Direction) (v : Readings) (a : ℝ) : Prop :=
  ∃ δ : ℝ, Compared (rescale p v) (freeValues b) δ ∧
    max ‖balance w (rescale p v)‖ ‖defect p w (rescale p v) a‖ + δ ≤ threshold b

theorem relative_conserved {w : Direction} {v : Readings} (h : Conserved w v) (b : Free) :
    Conserved w (relative b v) := by
  unfold Conserved at h
  simp only [Conserved,relative,← mul_div_assoc,← add_div,h,zero_div]

variable {b : Free} {p : Frame} {w : Direction} {v : Readings} {a δ : ℝ}

theorem exact_measured (b : Free) (h : Ward p v w a)
    (c : Compared (rescale p v) (freeValues b) δ) (t : δ ≤ threshold b) :
    Measured b p w v a := by
  have u := (mul_eq_zero.mp h.conservation).resolve_left
    (Complex.ofReal_ne_zero.mpr (div_pos p.hΛ p.hr).ne')
  have e : balance w (rescale p v) = 0 := by
    simp only [balance,rescale]
    linear_combination (↑(p.S^2*p.h^2) : ℂ) * u
  have d : defect p w (rescale p v) a = 0 := by
    have w₀ := scaled_flux h
    unfold FluxIdentity at w₀
    rw [defect,w₀,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (gain_pos p).ne'),
      sub_self]
  refine ⟨δ,c,?_⟩
  simpa only [e,d,norm_zero,max_self,zero_add] using t

theorem Measured.calibration (u : Measured b p w v a) :
    1/2 ≤ ‖w.σ‖ ∧ b.c * physicalScale p w / 2 ≤ a ∧
      a ≤ 3 * (b.c * physicalScale p w) / 2 ∧ b.c * gain p / 4 ≤ a := by
  obtain ⟨δ,k,t⟩ := u
  let V := rescale p v
  let d := balance w V
  let e := defect p w V a
  have q := compared_add (bounded w V d e) k
  rw [physicalScale,← mul_assoc b.c]
  exact two_sided (relative_conserved (conserve w V e) b) (relative_identity (action w V p a) b)
    (relative_close q t) (budget_one b) (threshold_pay t) (mul_pos b.hc (gain_pos p)).le

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.relative_conserved
#print axioms SectorGap.FiniteCell.exact_measured
#print axioms SectorGap.FiniteCell.Measured.calibration
