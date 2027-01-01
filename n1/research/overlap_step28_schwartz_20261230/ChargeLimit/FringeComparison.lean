import ChargeLimit.FringeTail
import ChargeLimit.FringeRatio

/-! The mixed logarithmic Hessian changes by at most a polynomial times the explicit tail mass. -/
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

theorem Setup.comparison (T : Setup c) (m : Tiles c M) (hb : 1 ≤ β)
    (hs : risk N β T.a ≤ 1/2) (Y Z : Chart.Field N) :
    |hessian (freeEnergy (confined T.r β c)) 0 Y Z -
      hessian (freeEnergy (partition T.r β)) 0 Y Z| ≤
      6 * hcap M β Y Z * risk N β T.a := by
  have R := T.region hb
  rw [T.fit.log_second T.profile,R.log_second]
  exact ratio_error (R.original N) (T.fit.positive T.profile N β) (T.retained hb hs)
    (R.mass_error T.profile T.pos T.plateau N)
    (T.ref_second m hb Y Z) (T.tail_second m hb Y Z)

lemma lift_bound (g : Core q K) (d : Coarse N) : ‖lift d‖ ≤ K := by
  refine (pi_norm_le_iff_of_nonneg g.scale.le).mpr fun x => ?_
  rw [Real.norm_eq_abs]
  exact (g.pulse d x).trans (mul_le_of_le_one_right g.scale.le (pow_le_one₀ g.pos.le g.lt.le))

def entry (β : ℝ) (c : SU2 → ℝ) (d e : Coarse N) :=
  actual β c N (LocalResponse.spike d) (LocalResponse.spike e)

theorem Setup.entry_bound (T : Setup c) (m : Tiles c M) (g : Core q K) (hb : 1 ≤ β)
    (hs : risk N β T.a ≤ 1/2) (d e : Coarse N) :
    |entry β c d e - reference T.r β d e| ≤
      36 * size M β N ^ 2 * K^2 * risk N β T.a := by
  rw [entry,T.fit.frechet T.profile,correction_eq,reference]
  change |(_ - β * hessian wilson 0 (lift d) (lift e)) - (_ - _)| ≤ _
  rw [sub_sub_sub_cancel_right]
  refine (T.comparison m hb hs (lift d) (lift e)).trans ?_
  have hh := mul_le_mul (lift_bound g d) (lift_bound g e) (norm_nonneg _) g.scale.le
  have he := mul_le_mul_of_nonneg_left hh (sq_nonneg (size M β N))
  have ht := mul_le_mul_of_nonneg_right he (risk_pos N β T.a).le
  unfold hcap
  linarith only [ht]

end ChargeLimit.BoxLaw
