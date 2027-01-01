import ChargeLimit.OrbitPatch.Cost

/-! On an orbit meeting the inner ball, rotations in a product cap give a uniform lower bound on the normalizing mass. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}

lemma small_mass (N : ℕ+) (hδ : 0 < δ) :
    (rotations N).real (ball 1 δ) = Gibbs.mass δ ^ count N := by
  rw [← Bulk.cap_eq _ hδ,Gibbs.cap_mass _ hδ,TreeHaar.card_sites]
  rfl

lemma inner (hL : 0 ≤ L) (hδ : 0 < δ) (hv : dist V 1 ≤ δ) :
    Gibbs.mass δ ^ count N * Real.exp (-L*(3*δ)) ≤ mean (tilt L) V := by
  have hh : ∀ g ∈ ball (1:Links (Lattice N)) δ,
      Real.exp (-L*(3*δ)) ≤ tilt L (gaugeTransform g V) := by
    intro g hg
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hL)
    exact (close V g).trans (by linarith only [hv,mem_ball.mp hg])
  rw [← small_mass N hδ,mean,← smul_eq_mul,← setIntegral_const]
  exact (setIntegral_mono_on (integrable_const _)
    (integrable (tilt_cont L _) _).integrableOn measurableSet_ball hh).trans
      (setIntegral_le_integral (integrable (tilt_cont L _) _)
        (Eventually.of_forall fun _ => (tilt_pos ..).le))

lemma pay (N : ℕ+) (h : 2 ≤ Real.exp (β*δ) * Gibbs.mass δ) :
    2 * Real.exp (-(β * count N)*(4*δ)) ≤
      Gibbs.mass δ ^ count N * Real.exp (-(β * count N)*(3*δ)) := by
  have ht := le_self_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (Bulk.count_pos N).ne'
  have hh := ht.trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h (count N))
  rw [mul_pow,← Real.exp_nat_mul] at hh
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
  rw [mul_comm _ (Gibbs.mass δ ^ _),mul_assoc,← Real.exp_add]
  congr 2
  ring

end ChargeLimit.OrbitPatch
