import ChargeLimit.Bulk.Dilation

/-! Integrate a common grid without selecting an amplitude as a function of the field. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open LocalHaar (Space put cosines)
open Asymptotic (dim)
variable {E : Type} [Fintype E] {N : ℕ+} {t a d b r s J K H : ℝ}
  {f : Links E → ℝ} {u : Space E} {g : Space E → ℝ} {x : Links E} {W : LocalHaar.Window}

lemma angular_sum (hg : Continuous g) (hp : ∀ u, 0 ≤ g u) (hr : 0 ≤ r) (ha : r ≤ a)
    {n : ℕ} (h : ∀ u : Space E, ‖u‖ ≤ r →
      H ≤ ∑ j ∈ Finset.range n, g (sample n j • u)) :
    H * volume.real (closedBall (0:Space E) r) ≤
      n * (8^Fintype.card E * ∫ u in closedBall 0 a, g u) := by
  have hc (j : ℕ) : Continuous (fun u : Space E => g (sample n j • u)) :=
    by fun_prop
  have hi := continuous_finsetSum (Finset.range n) fun j _ => hc j
  have ht := setIntegral_mono_on
    (integrableOn_const measure_closedBall_lt_top.ne)
    (angular_integrable hi r) measurableSet_closedBall
    (f:=fun _ => H) (fun u hu => h u (mem_closedBall_zero_iff.mp hu))
  rw [setIntegral_const,smul_eq_mul,mul_comm,
    integral_finsetSum _ (fun j _ => angular_integrable (hc j) r)] at ht
  refine ht.trans ((Finset.sum_le_sum (s:=Finset.range n) (fun j hj =>
    angular_bound hg hp hr ha (sample_bounds (Finset.mem_range.mp hj)).1
      (sample_bounds (Finset.mem_range.mp hj)).2)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

lemma scaled_mass (h : LocalFormula W E J) (hr : 0 ≤ r) :
    (Gibbs.mass (W.d/2) * r^3)^Fintype.card E ≤
      J * volume.real (closedBall (0:Space E) r) := by
  have hd := formula_mass h
  have hd' : Gibbs.mass (W.d/2)^Fintype.card E ≤ J * volume.real (ball (0:Space E) 1) := by
    rw [Measure.addHaar_real_closedBall volume _ W.pos.le] at hd
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ h.1.le)
    exact mul_le_of_le_one_left measureReal_nonneg (pow_le_one₀ W.pos.le W.small)
  rw [Measure.addHaar_real_closedBall volume _ hr,mul_pow,← pow_mul,mul_comm 3,
    ← Asymptotic.dimension,mul_comm (Gibbs.mass _ ^ _),mul_left_comm J]
  exact mul_le_mul_of_nonneg_left hd' (by positivity)

end ChargeLimit.Bulk
