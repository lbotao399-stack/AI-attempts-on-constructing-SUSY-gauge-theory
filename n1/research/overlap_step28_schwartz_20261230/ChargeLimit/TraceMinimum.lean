import ChargeLimit.ParityPinch
import ChargeLimit.JointEstimate

/-! The constrained global minimum on a common mass ball and its effective energy approximation. -/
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

lemma exact_ball (L : Bounds c) {a : ℝ} (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ∀ {N : ℕ+} (A : Tree.Links N), Forest.mass A < d →
      ‖A‖ < a ∧ Optimum.minimum (Tree.lift A 1) = L.reduced 0 A := by
  obtain ⟨U⟩ := Chart.Coordinates.control L
  obtain ⟨d,hd,hg⟩ := Chart.Coordinates.total_small U.radius_pos ha
  refine ⟨d,hd,?_⟩
  intro N A hA
  obtain ⟨he,hf,hh⟩ := hg A hA
  exact ⟨he,by rw [U.profile_zero hh,hf]⟩

lemma on_ball (ha : Forest.mass A ≤ BoxLaw.area N^2) (hd : 0 < δ)
    (ht : |t| * BoxLaw.area N ≤ Real.sqrt δ / 2) :
    Forest.mass (t • A) < δ := by
  rw [Chart.Coordinates.total_smul]
  have hc := pow_le_pow_left₀ (mul_nonneg (abs_nonneg t) (area_pos N).le) ht 2
  rw [mul_pow,sq_abs,div_pow,Real.sq_sqrt hd.le] at hc
  exact (mul_le_mul_of_nonneg_left ha (sq_nonneg t)).trans_lt
    (hc.trans_lt (by linarith only [hd]))

theorem minimum_quartic (L : Bounds c) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ {N : ℕ+} {A : Tree.Links N},
      Polarized A → Forest.mass A < a →
      |Optimum.minimum (Tree.lift A 1) - Tree.effective A/4| ≤ C * ‖A‖^2 * Forest.mass A := by
  obtain ⟨a,C,ha,hC,h⟩ := quartic_section L
  obtain ⟨d,hd,hg⟩ := exact_ball L ha
  refine ⟨d,C,hd,hC,?_⟩
  intro N A ho hA
  obtain ⟨he,hf⟩ := hg A hA
  rw [hf]
  exact h ho he.le

end ChargeLimit.BoxLaw
