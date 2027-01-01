import ChargeLimit.NearRay.Bound

/-! The full cost for a shrinking grid includes the number of nodes. The angular factor has no fixed exponential overhead per site. -/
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

def toll (H : Disk) (N : ℕ+) (r : ℝ) (D : ℕ) :=
  factor D (steps H N r) * (steps H N r:ℝ) * inflate N D

lemma toll_pos (H : Disk) (N : ℕ+) (r : ℝ) (hd : 0 < D) : 0 < toll H N r D :=
  mul_pos (mul_pos (factor_pos hd _) (Nat.cast_pos.mpr (steps_pos ..))) (Real.exp_pos _)

theorem Test.integrate (T : Test N a r C D f g) (hd : 0 < D) (hr : r ≤ H.radius)
    (ha : a ≤ 1) (hb : 0 ≤ a) (hc : 0 ≤ C) :
    reference (opposite N) 0 * (∫ X in closedBall 0 a, lift f X) ≤
      toll H N r D * C * ∫ X in closedBall 0 a, lift g X := by
  let n := steps H N r
  have ht (j : ℕ) : Continuous (fun X => lift g (turn D n j • X)) :=
    (lift_cont T.target).comp (by fun_prop)
  have hg := continuous_finsetSum (Finset.range n) fun j _ => ht j
  have hl := setIntegral_mono_on
    (Bulk.angular_integrable (continuous_const.mul (lift_cont T.source)) a)
    (Bulk.angular_integrable (continuous_const.mul hg) a)
    measurableSet_closedBall (fun X hX => T.bound hd hr ha hc X (mem_closedBall_zero_iff.mp hX))
  simp only [Pi.mul_apply] at hl
  rw [integral_const_mul,integral_const_mul,integral_finsetSum _
    (fun j _ => Bulk.angular_integrable (ht j) a)] at hl
  have hh := Finset.sum_le_sum (s:=Finset.range n) fun j hj =>
    angular (lift_cont T.target) (lift_nn T.good) hb hd (Finset.mem_range.mp hj)
  refine hl.trans ((mul_le_mul_of_nonneg_left hh
    (mul_nonneg (factor_pos hd _).le hc)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,toll]
  dsimp [n]
  ring

end ChargeLimit.NearRay
