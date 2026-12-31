import ChargeLimit.AnchorPort
import ChargeLimit.AnchorBound

/-! The three numerical readings are squared norms and a signed difference of squared norms. In the last row the drift cancels when comparing two trials. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

variable {T : QuantumTheory} {B : TestFamily}

namespace Port
variable (p : Port B) (W : SectorBase T) (V : Kinematics T)

lemma divergence (x : Fit) :
    atFit (vacuumNumber (kinBase W)) (p.probe 0) x = (‖(p.frame (kinBase W)).div x‖^2 : ℝ) := by
  rw [← p.div_eq]
  exact norm_error W p.div x

lemma variation (x : Fit) :
    atFit (vacuumNumber (kinBase W)) (p.probe 1) x = (‖(p.frame (kinBase W)).changeAt x‖^2 : ℝ) := by
  rw [← p.variation_eq]
  exact norm_error W p.single x

def driftAt (m : Word → ℂ) :=
  2 * ∑ μ, sigma μ p.a.2.2 p.a.2.2 * vector m (.bilinear true) p.a.2.1 μ

lemma diagonal (x : Fit) : atFit (vacuumNumber V) (p.probe 2) x =
    ((p.frame V).energy x : ℂ) - p.driftAt (vacuumNumber V) := by
  change comparison (vacuumNumber V) p.both (x 0) (x 1) (x 2) 1 = _
  simp only [comparison,both,one_mul,gram_right,gram_left]
  change ⟪(p.frame V).right x,(p.frame V).right x⟫_ℂ +
    ⟪(p.frame V).act x,(p.frame V).act x⟫_ℂ - _ = _
  rw [Frame.energy_eq,add_comm (‖_‖^2),Complex.ofReal_add,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow,Complex.ofReal_pow]
  rfl

lemma energy_diff (x u : Fit) (hu : atFit (vacuumNumber V) (p.probe 2) u = 0) :
    ‖atFit (vacuumNumber V) (p.probe 2) x‖ = |(p.frame V).energy x - (p.frame V).energy u| := by
  rw [p.diagonal] at hu
  rw [p.diagonal,← sub_eq_zero.mp hu,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

lemma div_norm (x : Fit) :
    ‖atFit (vacuumNumber (kinBase W)) (p.probe 0) x‖ = ‖(p.frame (kinBase W)).div x‖^2 := by
  rw [p.divergence W,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

lemma change_norm (x : Fit) :
    ‖atFit (vacuumNumber (kinBase W)) (p.probe 1) x‖ = ‖(p.frame (kinBase W)).changeAt x‖^2 := by
  rw [p.variation W,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

end Port

end ChargeLimit.Stability
