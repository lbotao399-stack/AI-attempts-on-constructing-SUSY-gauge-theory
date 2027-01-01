import ChargeLimit.FringeFaces
import ChargeLimit.FringeCos

/-! Relative bounds through three derivatives of the actual and reference factors, with the same polynomial scale. -/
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

lemma Tiles.jac (h : Tiles c M) (hx : ‖X‖ ≤ 1) :
    Jet jacobian X (jacobian X) (bulk N * M) := by
  have hs := Jet.prod Finset.univ (u:=fun (e : TreeHaar.Free N) (Y : Chart.Field N) => Real.cos (Y (mid e)))
    (w:=fun e => Real.cos (X (mid e))) fun e _ => h.middle hx e
  rw [Finset.card_univ] at hs
  exact hs.mono le_rfl (mul_le_mul_of_nonneg_right (bulk_free N) h.pos.le)

lemma Tiles.unfolded (h : Tiles c M) (hx : ‖X‖ ≤ 1) (hb : 1 ≤ β) :
    Jet (plain β) X (6 * plain β X) (1 + β * (bulk N * M) + bulk N * M) := by
  exact ((h.exp hx hb).mul (h.jac hx)).mono (le_of_eq (mul_assoc _ _ _)) le_rfl

lemma Tiles.weights (h : Tiles c M) (hx : ‖X‖ ≤ 1) (hb : 1 ≤ β) :
    Jet (plain β) X (6 * plain β X) (size M β N) ∧
    Jet (dressed β c) X (6 * plain β X) (size M β N) := by
  have hs := size_bound h.one hb N
  have he := h.unfolded hx hb
  have hm := mul_nonneg (zero_le_one.trans (bulk_one N)) h.pos.le
  exact ⟨he.mono le_rfl ((le_add_of_nonneg_right hm).trans hs),
    (he.mul (h.product hx)).mono (mul_one _).le hs⟩

end ChargeLimit.BoxLaw
