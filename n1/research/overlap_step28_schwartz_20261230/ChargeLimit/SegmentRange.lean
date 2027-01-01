import ChargeLimit.PulseMajor

/-! A single dimensionless neighborhood for the small affine ray. -/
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

def reach (K a : ℝ) := min (min 1 (a/2)) (rate K / (2*K))

lemma reach_pos (hk : 0 < K) (ha : 0 < a) : 0 < reach K a := by
  have hp := rate_pos hk
  unfold reach
  positivity

structure Segment (K a : ℝ) (N : ℕ+) (t : ℝ) : Prop where
  one : |t| ≤ 1
  inner : |t| ≤ a/2
  area : |t| ≤ 1 / BoxLaw.area N
  rate : K * |t| ≤ BoxLaw.rate K / BoxLaw.area N / 2

lemma segment (hk : 0 < K) (ht : |t| * area N ≤ reach K a) :
    Segment K a N t := by
  obtain ⟨h1,h2⟩ := le_min_iff.mp ht
  obtain ⟨h3,h4⟩ := le_min_iff.mp h1
  have hn := area_pos N
  have h5 : |t| ≤ |t| * area N := le_mul_of_one_le_right (abs_nonneg _) (area_one N)
  refine ⟨h5.trans h3,h5.trans h4,(le_div_iff₀ hn).2 h3,?_⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ hn]
  linarith only [(le_div_iff₀ (by positivity : 0 < 2*K)).mp h2]

lemma Segment.mono (h : Segment K a N t) (hk : 0 < K) (hs : |s| ≤ |t|) :
    Segment K a N s :=
  ⟨hs.trans h.one,hs.trans h.inner,hs.trans h.area,
    (mul_le_mul_of_nonneg_left hs hk.le).trans h.rate⟩

lemma Segment.exp (h : Segment K a N t) (hb : 0 ≤ β) (F : Flat N → ℝ) (u : Flat N) :
    Real.exp (K * controlScale β F u * ‖t‖) ≤ halfFuel K β F u := by
  rw [halfFuel,Real.norm_eq_abs,Real.exp_le_exp]
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h.rate (scale_pos hb F u).le).trans_eq (by ring)

end ChargeLimit.BoxLaw
