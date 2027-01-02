import ExactContacts.PhysicalEnergy
import LatticeMove.Shift

/-!
# Translation invariance of the actual unsigned massless density on A
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open LatticeMove Curvature
attribute [local instance] Radial.linkProb

theorem site_move (x y : Site n) : ∃ τ : Move n, τ.site x = y ∧ τ.sgn x = 1 := by
  let v := fun μ => ((coord y μ).val : ℤ) - (coord x μ).val
  have h : ∀ μ, 0 ≤ ((coord x μ).val : ℤ) + v μ ∧ ((coord x μ).val : ℤ) + v μ < n := by
    intro μ
    dsimp [v]
    omega
  obtain ⟨u,w⟩ := translate_inner h
  refine ⟨translate v,site_ext fun μ => Fin.ext ?_,u⟩
  have s := w μ
  rw [show v μ = ((coord y μ).val : ℤ) - (coord x μ).val from rfl] at s
  omega

theorem unit_jacobian (b : Geometry) (τ : Move b.n) : τ.jacobian = 1 := by
  have h : denominator (n:=b.n) 0 0 ≠ 0 := by
    have k : 0 < ‖denominator (n:=b.n) 0 0‖ := positive b false le_rfl
    exact norm_pos_iff.mp k
  have t := τ.raw_move 0 0 fun _ => 1
  simp only [map_one, ←Move.vacuum_eq] at t
  exact mul_right_cancel₀ h (by rw [one_mul]; exact t.symm)

theorem weight_cfg (b : Geometry) (τ : Move b.n) (β : ℝ) (U : Config b.n) :
    weight false β (τ.cfg U) = weight false β U := by
  have t := τ.berezin_sub U 0 1
  rw [map_one,unit_jacobian b,one_mul,← Move.vacuum_eq,← Move.vacuum_eq] at t
  apply Complex.ofReal_injective
  rw [←vacuum_density_A b,←vacuum_density_A b,τ.density_cfg,t]

theorem absolute_move (b : Geometry) (τ : Move b.n) (β : ℝ) (f : Config b.n → ℝ) :
    (∫ U, f (τ.cfg U) * weight false β U ∂linkMeasure b.n) =
      ∫ U, f U * weight false β U ∂linkMeasure b.n := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal,←τ.integral_cfg
    (fun U => ((f U * weight false β U : ℝ) : ℂ))]
  simp only [weight_cfg b]

theorem absolute_at (b : Geometry) (β : ℝ) (F : Site b.n → Config b.n → ℝ)
    (w : ∀ τ : Move b.n, ∀ x, τ.sgn x = 1 → ∀ U, F (τ.site x) U = F x (τ.cfg U))
    (x y : Site b.n) :
    (∫ U, F x U * weight false β U ∂linkMeasure b.n) =
      ∫ U, F y U * weight false β U ∂linkMeasure b.n := by
  obtain ⟨τ,t,h⟩ := site_move x y
  rw [← t,← absolute_move b τ β (F x)]
  simp only [w τ x h]

end ExactContacts.Fluctuation
