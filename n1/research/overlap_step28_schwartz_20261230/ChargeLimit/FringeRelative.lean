import ChargeLimit.FringeWeight
import ChargeLimit.FringeAverage

/-! Uniform pointwise Hessian bounds after dividing by the uncut weight at the same point. -/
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

def hcap (M β : ℝ) (Y Z : Chart.Field N) := 6 * size M β N ^ 2 * ‖Y‖ * ‖Z‖

lemma hcap_nn (M β : ℝ) (Y Z : Chart.Field N) : 0 ≤ hcap M β Y Z := by
  unfold hcap
  positivity

lemma relative_jet (hx : ‖embed N u‖ < 1)
    (h : Jet Q (embed N u) (6 * plain β (embed N u)) (size M β N))
    (he : Q =ᶠ[𝓝 (embed N u)] P) (Y Z : Chart.Field N) :
    |relativeH β P Y Z u| ≤ hcap M β Y Z := by
  have hd := density_pos β u
  have hh := jet_hess h Y Z
  have hp : plain β (embed N u) = density (potential β) u := eq_plain hx.le _
  rw [hp,hessian,he.fderiv.fderiv_eq] at hh
  rw [relativeH,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact hh.trans_eq (by unfold hcap; ring)

theorem Tiles.relative (h : Tiles c M) (hb : 1 ≤ β)
    (hx : ‖embed N u‖ < 1) (Y Z : Chart.Field N) :
    |relativeH β (boltz (energy β)) Y Z u| ≤ hcap M β Y Z ∧
    |relativeH β (marked β c) Y Z u| ≤ hcap M β Y Z := by
  obtain ⟨hp,hq⟩ := h.weights hx.le hb
  exact ⟨relative_jet hx hp (plain_germ hx β) Y Z,
    relative_jet hx hq (dressed_germ hx β c) Y Z⟩

lemma Fit.embed (J : Fit η r) (hu : u ∈ closedBall 0 r) : ‖BoxLaw.embed N u‖ < 1 :=
  (in_cube le_rfl hu).trans_lt (by linarith only [J.twice,J.W.small])

end ChargeLimit.BoxLaw
