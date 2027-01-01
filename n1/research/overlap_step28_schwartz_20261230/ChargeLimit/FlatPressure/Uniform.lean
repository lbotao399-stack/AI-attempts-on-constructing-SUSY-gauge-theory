import ChargeLimit.FlatPressure.Optimize

/-! Uniform asymptotic comparison with the free antiperiodic Pfaffian. The one-sided result includes the massless measure. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatPressure

open Bulk (count Estimates tilt charge barrier)
open FlatDet (above below tax reference vacuum)
open MassBound (partition marginal)
open Minor (fermionic bosonic)
variable {N L : ℕ+} {β r m x y u d a b s K : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

structure Comparison (c : SU2 → ℝ) where
  threshold : ℝ
  large : 1 ≤ threshold
  K : ℝ
  pos : 0 < K
  upper : ∀ {N : ℕ+} {β m : ℝ}, threshold ≤ β → m ∈ Icc (0:ℝ) 1 →
    excess N β c m ≤ K * mesh N β
  lower : ∀ {N : ℕ+} {β m : ℝ}, threshold ≤ β → m ∈ Ioc (0:ℝ) 1 →
    -(tax m * (K * mesh N β)) ≤ excess N β c m

theorem comparison (hc : IsCutoff c) : Nonempty (Comparison c) := by
  obtain ⟨H⟩ := Bulk.pressure hc
  have hp := constant_pos H
  refine ⟨⟨max (2*H.threshold) (coefficient^3),le_max_of_le_left (by linarith only [H.large]),
    2*constant H,by positivity,?_,?_⟩⟩
  · intro N β m hb hm
    obtain ⟨hh,hc'⟩ := max_le_iff.mp hb
    obtain ⟨L,hl,hs,he⟩ := optimize H N hc'
    exact (upper_log H hc hh hl hs hm).trans he
  intro N β m hb hm
  obtain ⟨hh,hc'⟩ := max_le_iff.mp hb
  obtain ⟨L,hl,_,he⟩ := optimize H N hc'
  exact (neg_le_neg (mul_le_mul_of_nonneg_left he (FlatDet.tax_nn m))).trans
    (lower_log H hc hh hl hm)

lemma mesh_positive (N : ℕ+) (hb : 0 < β) : 0 < mesh N β :=
  add_pos (inv_pos.mpr (width_pos N)) (inv_pos.mpr (Real.rpow_pos_of_pos hb _))

theorem Comparison.bound (H : Comparison c) (N : ℕ+) (hb : H.threshold ≤ β)
    (hm : m ∈ Ioc (0:ℝ) 1) : |excess N β c m| ≤ tax m * (H.K * mesh N β) := by
  have ht : 1 ≤ tax m := (by norm_num : (1:ℝ) ≤ 2).trans (le_add_of_nonneg_right (by positivity))
  have hh := mesh_positive N (zero_lt_one.trans_le (H.large.trans hb))
  exact abs_le.mpr ⟨H.lower hb hm,(H.upper hb ⟨hm.1.le,hm.2⟩).trans
    (le_mul_of_one_le_left (mul_pos H.pos hh).le ht)⟩

end ChargeLimit.FlatPressure
