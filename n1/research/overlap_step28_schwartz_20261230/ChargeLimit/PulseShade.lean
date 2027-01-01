import ChargeLimit.RadialBudget

/-! A continuous majorant for the exceptional set where the cutoff need not be constant. -/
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

def shade (a : ℝ) (u : Flat N) := min 1 (max 0 (4 * ‖u‖ / a - 1))

lemma shade_range (a : ℝ) (u : Flat N) : shade a u ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma shade_regular (r a : ℝ) (N : ℕ+) : Regular r (shade (N:=N) a) := by
  have hc : Continuous (shade (N:=N) a) := by unfold shade; fun_prop
  exact fun _ _ => hc.continuousAt

lemma shade_inner (ha : 0 < a) (hu : ‖u‖ < a/4) : shade a u = 0 := by
  rw [shade,max_eq_left (sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by linarith))),
    min_eq_right zero_le_one]

lemma shade_outer (ha : 0 < a) (hu : a/2 ≤ ‖u‖) : shade a u = 1 := by
  rw [shade,min_eq_left]
  exact (le_max_of_le_right (by
    rw [le_sub_iff_add_le,le_div_iff₀ ha]
    linarith))

lemma shade_band (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {β : ℝ}, Band C N β →
      1 ≤ β ∧ area N^8 * risk N β (a/4) ≤ 1 := by
  obtain ⟨C,hC,h⟩ := absorb 270 0 20 (show 0 < (a/4)^2/2048 by positivity)
  refine ⟨C,hC,?_⟩
  intro N β hb
  refine ⟨(h hb).1,le_trans (le_of_eq ?_) (h hb).2⟩
  unfold risk area
  ring

lemma Region.shade_bound (R : Region L r β) (ha : 0 < a)
    (ht : area N^8 * risk N β (a/4) ≤ 1) :
    avg r β (fun u : Flat N => area N^8 * shade a u) ≤ 1 := by
  have hh := R.excursion (by positivity : 0 < a/4) (shade_regular r a N)
    zero_le_one (fun u _ => by rw [abs_of_nonneg (shade_range a u).1]; exact (shade_range a u).2)
    (fun _ _ h => shade_inner ha h)
  rw [one_mul] at hh
  rw [avg_scale]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) (by positivity)).trans ht

end ChargeLimit.BoxLaw
