import ChargeLimit.PulseCover
import ChargeLimit.PulseFourth

/-! A normalized fourth-order integrable majorant on the logarithmic coupling band. -/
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

def halfFuel (K β : ℝ) (F : Flat N → ℝ) (u : Flat N) :=
  Real.exp (rate K * controlScale β F u / area N / 2)

theorem fourth_cover (hb : 0 ≤ β) (hk : 0 < K) (a : ℝ) (F : Flat N → ℝ) (u : Flat N) :
    jetScale β a F u ^ 4 * halfFuel K β F u ≤
      fourthFactor K * area N^4 * cover K β a F u := by
  have hn := area_pos N
  have hp := fourthFactor_pos K
  rcases le_total (area N^2 * shade a u) (controlScale β F u) with h|h
  · rw [jetScale,max_eq_left h]
    exact (fourth_inner hk hn (scale_pos hb F u).le).trans
      (mul_le_mul_of_nonneg_left (cover_floor K β a F u) (by positivity))
  rw [jetScale,max_eq_right h]
  refine (fourth_outer (n:=area N) (x:=rate K * controlScale β F u / area N)
    (shade_range a u)).trans ?_
  change area N^4 * cover K β a F u ≤ _
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (factor_one K)) (cover_pos _ _ _ _ _).le

theorem fourth_moment (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {β : ℝ}, Band C N β → 1 ≤ β ∧
      ∀ {c : SU2 → ℝ} {L : Bounds c} {r K : ℝ} {F : Flat N → ℝ},
      Region L r β → Controlled r β K F →
        ∃ G : Flat N → ℝ, Regular r G ∧ avg r β G ≤ fuelBound + 1 ∧
          ∀ u : Flat N, 0 < G u ∧
            jetScale β a F u ^ 4 * halfFuel K β F u ≤ fourthFactor K * area N^4 * G u := by
  obtain ⟨C,hC,h⟩ := shade_band ha
  refine ⟨C,hC,?_⟩
  intro N β hβ
  refine ⟨(h hβ).1,?_⟩
  intro c L r K F R H
  exact ⟨cover K β a F,H.cover_regular a,H.cover_bound R ha (h hβ).2,
    fun u => ⟨cover_pos _ _ _ _ _,fourth_cover R.beta.le H.pos a F u⟩⟩

end ChargeLimit.BoxLaw
