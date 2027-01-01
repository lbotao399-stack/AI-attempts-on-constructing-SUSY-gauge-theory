import ChargeLimit.ParityUniform
import ChargeLimit.LayerUniform

/-! Homogeneous continuation of the layer expansion and its bilinear form to an arbitrary reversed vector. -/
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

lemma Reversed.add (h : Reversed X) (g : Reversed Y) : Reversed (X+Y) := by
  unfold Reversed at *
  rw [map_add,h,g,neg_add]

lemma shrink (ha : 0 < a) (hx : ‖X‖ ≤ a) : ‖a⁻¹ • X‖ ≤ 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha,mul_one]
  exact hx

lemma norm_trial (h : Reversed X) (ha : 0 < a) (hx : ‖X‖ ≤ a) :
    ∃ Y : Chart.Field N, Reversed Y ∧ ‖Y‖ ≤ 1 ∧ a • Y = X :=
  ⟨_,h.scale _,shrink ha hx,smul_inv_smul₀ ha.ne' _⟩

lemma bilinear_scale (H : Bilinear N) (X : Chart.Field N) (t : ℝ) :
    H (t • X) (t • X) = H X X * t^2 := by
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

lemma Expansion.scaled (h : Expansion r β c N δ B)
    (ho : Reversed X) (ha : 0 < a) (hx : ‖X‖ ≤ a) :
    |layerForm r β c N X X| ≤ B * area N^2 * a^2 := by
  obtain ⟨Y,hy,hh,rfl⟩ := norm_trial ho ha hx
  rw [bilinear_scale,abs_mul,abs_of_nonneg (sq_nonneg a)]
  exact mul_le_mul_of_nonneg_right (h.bounded hy hh) (sq_nonneg _)

lemma Expansion.approximate (h : Expansion r β c N δ B)
    (ho : Reversed X) (ha : 0 < a) (hx : ‖X‖ ≤ a) (ht : a * area N ≤ δ) :
    1/2 ≤ surface r β c X / surface r β c (0:Chart.Field N) ∧
    |layerLog r β c X - layerForm r β c N X X| ≤ B * area N^4 * a^4 := by
  obtain ⟨Y,hy,hh,rfl⟩ := norm_trial ho ha hx
  rw [bilinear_scale]
  exact h.estimate hy hh (by rwa [abs_of_pos ha])

end ChargeLimit.BoxLaw
