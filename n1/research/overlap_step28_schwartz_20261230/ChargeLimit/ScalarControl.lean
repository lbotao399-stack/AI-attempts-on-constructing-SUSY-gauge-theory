import ChargeLimit.DiskVolume
import ChargeLimit.VacuumSelection

/-! A bounded holomorphic scalar with one good value gives both
the deficit moment and the integrability needed by the log derivative
argument. Only one small power in the energy estimate is used. -/
noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace ChargeLimit.Selection
variable {a b x y d k V : ℝ} {r e : ℝ → ℝ}
variable {R D K : ℝ} {e₀ H : ℝ → ℝ} {f : ℂ → ℂ}

structure Scalar (a b R D K : ℝ) (f : ℂ → ℂ) (e H : ℝ → ℝ) : Prop where
  radius : 0 < R
  slack : 0 ≤ D
  constant : 0 < K
  disk : ∃ c : ℂ, ∃ M V : ℝ, 1 ≤ V ∧ Disk.Window a b c R ∧
    DifferentiableOn ℂ f (closedBall c (9*R)) ∧
    (∀ z ∈ closedBall c (9*R), ‖f z‖ ≤ Real.exp M) ∧ Real.exp (M-D*V) ≤ ‖f c‖ ∧
    ∀ x ∈ Ioc a b, f x ≠ 0 → H x ≤ Disk.loss M f x / V
  measurable : AEMeasurable H (volume.restrict (Ioc a b))
  reading : AEMeasurable e (volume.restrict (Ioc a b))
  energy : ∀ x ∈ Ioc a b, f x ≠ 0 →
    |e x| ≤ K * Real.exp (Disk.exponent D * H x)

namespace Scalar
variable (h : Scalar a b R D K f e H)
include h

theorem moment :
    (∀ᵐ x : ℝ ∂volume.restrict (Ioc a b), f x ≠ 0) ∧
    IntegrableOn (fun x => Real.exp (Disk.exponent D * H x) ^ 2) (Ioc a b) ∧
    (∫ x in Ioc a b, Real.exp (Disk.exponent D * H x) ^ 2) ≤ 36*R := by
  obtain ⟨c,M,V,hv,I,ha,hu,hl,hd⟩ := h.disk
  have h₁ := (Real.exp_pos _).trans_le hl
  have h₂ := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp] at h₂
  have hc : Disk.Cap c R M f := ⟨h.radius,ha,hu,norm_pos_iff.mp h₁⟩
  apply I.exponential hc h.slack hv _ h.measurable hd
  unfold Disk.loss
  linarith

theorem integrable : IntegrableOn e (Ioc a b) := by
  have hi : IntegrableOn (fun x : ℝ => (1:ℝ)) (Ioc a b) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hb := (hi.add h.moment.2.1).const_mul K
  apply hb.mono' h.reading.aestronglyMeasurable
  filter_upwards [h.moment.1,ae_restrict_mem measurableSet_Ioc] with x hn hx
  rw [Real.norm_eq_abs]
  refine (h.energy x hx hn).trans (mul_le_mul_of_nonneg_left ?_ h.constant.le)
  let z := Real.exp (Disk.exponent D * H x)
  change z ≤ 1 + z^2
  nlinarith only [sq_nonneg z,sq_nonneg (z-1)]

end Scalar
end ChargeLimit.Selection
