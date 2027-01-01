import ChargeLimit.MIDQuartic

/-! The single-color link experiment is exactly even by a constant SU(2) half-turn. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.HardStep

open Screening (probe shape wilsonCost)
open Fluctuation (shift signedShift gaugeForm signedForm)
open Saddle.Matching (wilsonAt signedAt)
variable {i j : Fin 4} {β : ℝ} {N : ℕ+} {c : SU2 → ℝ} {A : Tree.Links N}
open Massless (increment)
open Thermal.Model (quarter)
open Thermal.Vacuum (curvature)
variable {t : ℝ}

lemma reverse (i : Fin 4) (f : Screening.Sites N) (t : ℝ) :
    Tree.lift (probe i f) (-t) =
      gaugeTransform (fun _ => (quarter 0)⁻¹) (Tree.lift (probe i f) t) := by
  funext ⟨x,j⟩
  rw [Screening.probe_eq,gaugeTransform,Screening.probe_eq,inv_inv]
  unfold Tree.axis Adapter.old
  rw [← FreeHessian.spin,FreeHessian.spin_arc,FreeHessian.parity,if_neg (by decide : (0:Fin 3) ≠ 2)]
  congr 1
  ring

lemma parity (T : Massless.Chart) (cut : Lattice N) {f : Screening.Sites N}
    (h : ComplexLink.length (probe i f) * |t| < T.radius) :
    increment cut (probe i f) (-t) = increment cut (probe i f) t := by
  have hr := T.domain.real _ _ (h.trans_le T.le)
  simp only [increment,Thermal.Vacuum.logPf,reverse,gluino_gauge cut _ _ hr,Matrix.mul_zero,
    Matrix.zero_mul]

theorem secant (T : Massless.Chart) (cut : Lattice N) {f : Screening.Sites N}
    (ht : t ≠ 0) (h : ComplexLink.length (probe i f) * |t| < T.radius) :
    |increment cut (probe i f) t / t^2 - curvature cut (Tree.lift (probe i f))| ≤
      (2/T.radius)^4 * t^2 * (Forest.mass (probe i f))^2 := by
  rw [div_sub' (pow_ne_zero 2 ht),abs_div,abs_of_pos (sq_pos_of_ne_zero ht)]
  apply (div_le_iff₀ (sq_pos_of_ne_zero ht)).mpr
  refine (quartic T cut h (parity T cut h)).trans_eq ?_
  rw [← ComplexLink.length_sq,mul_pow,show |t|^4 = (|t|^2)^2 by ring,sq_abs]
  ring

end ChargeLimit.HardStep
