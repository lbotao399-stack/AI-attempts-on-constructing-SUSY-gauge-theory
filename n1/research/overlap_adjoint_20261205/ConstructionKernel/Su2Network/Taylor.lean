import Su2Network.Collect

/-! Each ordered coefficient defines a continuous multilinear map. The charged sum controls its operator norm up to the stated radius. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {d : Window} {F : Chart n → ℂ} {b c : ℝ} {k : ℕ}

def productMap (v : Fin k → Label n) : ContinuousMultilinearMap ℂ (fun _ : Fin k => Chart n) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (v j))

theorem product_apply (v : Fin k → Label n) (u : Fin k → Chart n) :
    productMap v u = ∏ i, u i (v i) := by
  simp [productMap]

theorem product_le (v : Fin k → Label n) : ‖productMap v‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro u
  rw [product_apply,norm_prod,one_mul]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (u i) (v i)

def power (E : Expansion d F b c) : FormalMultilinearSeries ℂ (Chart n) ℂ :=
  fun k => ∑ v : Fin k → Label n, coefficient E ⟨k,v⟩ • productMap v

theorem power_apply (E : Expansion d F b c) (u : Fin k → Chart n) :
    power E k u = ∑ v : Fin k → Label n, coefficient E ⟨k,v⟩ * ∏ i, u i (v i) := by
  simp only [power,ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,
    product_apply,smul_eq_mul]

theorem power_norm (E : Expansion d F b c) (k : ℕ) :
    ‖power E k‖ ≤ ∑ v : Fin k → Label n, ‖coefficient E ⟨k,v⟩‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro v _
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro u
  rw [ContinuousMultilinearMap.smul_apply,smul_eq_mul,norm_mul,product_apply,norm_prod]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    fun i _ => norm_le_pi_norm (u i) _) (norm_nonneg _)

theorem power_eval (E : Expansion d F b c) {u : Chart n} (hu : Inside d.radius u) :
    HasSum (fun k => power E k (fun _ => u)) (F u) := by
  apply (collect_eval E hu).sigma
  intro k
  rw [power_apply]
  simp only [letters,monomial,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  exact hasSum_fintype _

theorem power_price (E : Expansion d F b c) :
    Summable (fun k => ‖power E k‖ * d.radius^k) ∧
    (∑' k, ‖power E k‖ * d.radius^k) ≤ b := by
  have hr := d.radius_pos
  have ht := (grouped E).1.sigma
  have hp (k : ℕ) : ‖power E k‖ * d.radius^k ≤
      ∑' v : Fin k → Label n, ‖coefficient E ⟨k,v⟩‖ * toll d ⟨k,v⟩ := by
    apply (mul_le_mul_of_nonneg_right (power_norm E k) (pow_nonneg hr.le _)).trans
    rw [Finset.sum_mul,tsum_fintype]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (toll_lower d ⟨k,v⟩) (norm_nonneg _)
  have hh := Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le k)) hp ht
  exact ⟨hh,(hh.tsum_le_tsum hp ht).trans ((grouped E).1.tsum_sigma.symm.le.trans (grouped E).2)⟩

theorem power_series (E : Expansion d F b c) :
    HasFPowerSeriesOnBall F (power E) 0 (ENNReal.ofReal d.radius) := by
  have hr := d.radius_pos
  refine ⟨?_,ENNReal.ofReal_pos.mpr hr,?_⟩
  · rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
    exact (power E).le_radius_of_summable_norm (r:=⟨d.radius,hr.le⟩) (power_price E).1
  intro u hu
  rw [Metric.emetric_ball,Metric.mem_ball,dist_zero_right] at hu
  rw [zero_add]
  exact power_eval E fun a => (norm_le_pi_norm u a).trans hu.le

end XuGap.Su2Construction.Network
end
