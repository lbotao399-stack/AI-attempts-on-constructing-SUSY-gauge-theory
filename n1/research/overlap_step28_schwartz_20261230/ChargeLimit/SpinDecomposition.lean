import ChargeLimit.AxisDirection
import ChargeLimit.Orientation
import ChargeLimit.SpatialRow
import ChargeLimit.BoostPull

/-! Reduction of all real spin transformations to spatial rotations
and a single boost subgroup. The final factor is the actual spin
element in the stabilizer, so the lift sign is retained. -/
noncomputable section
open Paper
namespace ChargeLimit.Rotation
open Physical Physical.Frames Ordered Reconstruction Wedge

lemma boost_polar {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (he : t^2-r^2=1) :
    ∃ s : ℝ, L (boost s) axis = polar r t := by
  have hp : 0 < t-r := by nlinarith
  have hi : (t-r)⁻¹ = t+r := inv_eq_of_mul_eq_one_right (by linarith)
  refine ⟨Real.log (t-r),?_⟩
  rw [boost_action]
  ext i
  fin_cases i <;>
    simp [realAction,polar,axis,Real.cosh_eq,Real.sinh_eq,Real.exp_neg,Real.exp_log hp,hi]
  ring

theorem decompose (A : Spin) :
    ∃ (B C : Spin) (s : ℝ), SpatialSpin B ∧ SpatialSpin C ∧ A = B * boost s * C := by
  let x := L A axis
  have ht : 0 < x 3 := by rw [show x 3 = lorentz A 3 3 from L_col A 3 3]; exact forward_time A
  have he : (x 3)^2-radius x^2=1 := by
    rw [← form_radius,show x = _ from rfl,quadratic,axis_pair]
    simp [axis]
  obtain ⟨s,hs⟩ := boost_polar ht (radius_nonneg x) he
  obtain ⟨B,hB,hx⟩ := polar_reach x
  have h : L (B * boost s) axis = x := by rw [L_mul,hs,hx]
  refine ⟨B,(B * boost s)⁻¹ * A,s,hB,?_,by group⟩
  rw [SpatialSpin,L_mul,← show L (B * boost s) axis = L A axis from h,inverse]

theorem Angular.lorentz {D : Data} (ha : Angular D) (hd : Envelope D) (hi : Isotropic D)
    (A : Spin) : GNS.RowInvariant D.moment 0 A := by
  obtain ⟨B,C,s,hB,hC,rfl⟩ := decompose A
  exact row_mul (row_mul (hi.row hd.regular hB) (ha.boost_row hd s)) (hi.row hd.regular hC)

theorem orient {x : X} (hx : lorentzForm x x < 0) :
    ∃ A : Spin, SpatialSpin A ∧ |L A x 3| < L A x 2 := by
  obtain ⟨B,hB,h⟩ := polar_reach x
  have he : L B⁻¹ x = polar (radius x) (x 3) := by
    simpa only [h] using inverse B (polar (radius x) (x 3))
  refine ⟨B⁻¹,hB.inv,?_⟩
  rw [he]
  change |x 3| < radius x
  rw [form_radius] at hx
  nlinarith [radius_nonneg x,sq_abs (x 3)]

end ChargeLimit.Rotation
