import ChargeLimit.ParityDrift
import ChargeLimit.ParityMean

/-! The classical energy has uniformly fourth-order error with a local amplitude and an extensive squared norm. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}
open Chart (Fiber Free seed sq)
variable {A : Tree.Links N} {j₀ : Fin 3}

lemma TileBound.value (m : TileBound M) (L : Bounds c) (ho : Reversed X)
    (hx : ‖X‖ ≤ r) (hr : r ≤ 1) :
    |action c 0 X - Tree.kinetic (Chart.links X) / 4| ≤ 12*M*r^2*Chart.sq X := by
  obtain ⟨t,ht,he⟩ := wilson_intermediate X
  have h : ‖t • X‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans hx
  have hh := m.quadratic (ho.scale t) ho (h.trans hr)
  have hd := hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (by have := m.pos; positivity : 0 ≤ 6*M)) (Chart.nonneg X))
  have hz : ‖(0 : Chart.Field N)‖ ≤ radius L := by rw [norm_zero]; exact (radius_pos L).le
  have hf := Chart.Bounds.flat L.valid X
  rw [Chart.diag,wilson_hess L hz] at hf
  rw [Chart.classical,Tree.wilson,← show wilson X = Force.action (Chart.field X) from rfl]
  apply abs_le.mpr
  constructor <;> linarith only [he,hf,(abs_le.mp hd).1,(abs_le.mp hd).2]

end ChargeLimit.BoxLaw
