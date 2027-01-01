import ChargeLimit.NearRay.Jacobian

/-! Integrating over the original angle window costs a factor at most exp(12 V/D) per sample. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open Haar (Links law Edge)
open LocalHaar (Space put cosines)
open Asymptotic (dim)
open Bulk (count)
open Fluctuation (pf)
open FlatDet (reference)
variable {N : ℕ+} {E : Type} [Fintype E] {t r J a b C : ℝ}
  {u : Space E} {W : LocalHaar.Window} {D n j : ℕ} {H : Disk}
  {f g : GaugeField N → ℝ}

def inflate (N : ℕ+) (D : ℕ) := Real.exp ((12:ℝ) * count N / D)

lemma dim_count (N : ℕ+) : dim (Edge N) = 12 * count N := by
  rw [Asymptotic.dimension,Bulk.edge_count]
  ring

lemma volume_price (N : ℕ+) (hd : 0 < D) (hj : j < n) :
    ((turn D n j)^dim (Edge N))⁻¹ ≤ inflate N D := by
  have ht := zero_lt_one.trans_le (show (1:ℝ) ≤ 2*turn D n j by linarith [half hd hj])
  have hs : 0 < turn D n j := by linarith
  have he := (inverse hd hj).trans
    ((add_comm _ _).le.trans (Real.add_one_le_exp _))
  rw [← inv_pow]
  refine (pow_le_pow_left₀ (by positivity) he _).trans_eq ?_
  rw [← Real.exp_nat_mul,dim_count,inflate,Nat.cast_mul,mul_one_div,Nat.cast_ofNat]

lemma angular {φ : Space (Edge N) → ℝ} (hc : Continuous φ) (hp : ∀ u, 0 ≤ φ u)
    (ha : 0 ≤ a) (hd : 0 < D) (hj : j < n) :
    (∫ u in closedBall 0 a, φ (turn D n j • u)) ≤
      inflate N D * ∫ u in closedBall 0 a, φ u := by
  have hs : 0 < turn D n j := lt_of_lt_of_le (by norm_num) (half hd hj)
  rw [Bulk.angular_scale _ _ hs]
  refine mul_le_mul (volume_price N hd hj) ?_ (integral_nonneg hp) (Real.exp_pos _).le
  exact setIntegral_mono_set (Bulk.angular_integrable hc _)
    (Eventually.of_forall hp) (Eventually.of_forall
      (closedBall_subset_closedBall (mul_le_of_le_one_left ha (bounds hd hj).2)))

end ChargeLimit.NearRay
