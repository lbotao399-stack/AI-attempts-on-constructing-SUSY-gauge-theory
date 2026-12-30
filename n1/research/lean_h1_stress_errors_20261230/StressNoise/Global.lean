import StressNoise.Prefix
import StressNoise.Test

/-! One bounded reciprocal must fit the entire prefix. The radius of the interval is allowed to depend on the data sequence. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.StressNoise

set_option maxHeartbeats 600000

open XuGap.VacuumStress Calibration
open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (cover : pointLabels C) {K : TensorBasis V}
    {z : ℕ → Momentum} (hz : DenseRange z)
variable {t : ℝ}

def pooled (v : ℕ → Triple) : Prop :=
  ∃ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, lowest (fit (v n)) k < n*ε

include P in
theorem pool_lower (ht : 0 ≤ t) (e : Menu K ↪ ℕ) {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    (∑ l ∈ Finset.range n, traceLoss C z t e l) ≤ lowest (pool (tape C z t e) n) k := by
  obtain ⟨x,_,hx⟩ := realized (pool (tape C z t e) n) hk
  rw [hx,pool_eval]
  exact Finset.sum_le_sum fun i _ => trace_lower P ht e i x

include P cover hz in
theorem recover_totals (ht : 0 ≤ t) (e : Menu K ↪ ℕ) {v : ℕ → Triple}
    (hv : totals v (tape C z t e)) :
    pooled v ↔ ∃ κ : ℝ, κ ≠ 0 ∧ weakNormalization C κ := by
  constructor
  · rintro ⟨k,h⟩
    apply (trace_mean P cover hz ht e).mp
    intro ε he N
    obtain ⟨M,hM⟩ := eventually_atTop.1 (totals_fit hv (Nat.cast_nonneg k) _ (half_pos he))
    obtain ⟨n,hn,hn'⟩ := h _ (half_pos he) (max N M)
    have hdiff := (abs_le.mp (hM n ((le_max_right _ _).trans hn))).1
    refine ⟨n,(le_max_left _ _).trans hn,?_⟩
    rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => (trace_bounds P ht e i).1))]
    exact (pool_lower P ht e (Nat.cast_nonneg k) n).trans_lt (by linarith only [hdiff,hn'])
  · rintro ⟨κ,_,h⟩
    obtain ⟨k,hk⟩ := exists_nat_gt |κ⁻¹|
    refine ⟨k,?_⟩
    intro ε he N
    obtain ⟨n,hn,hn',hn''⟩ := ((eventually_ge_atTop N).and
      ((eventually_gt_atTop 0).and (totals_fit hv (Nat.cast_nonneg k) _ (half_pos he)))).exists
    refine ⟨n,hn,?_⟩
    have hm := lowest_le (pool (tape C z t e) n) hk.le
    rw [pool_eval] at hm
    simp only [common_zero P ht e h,Finset.sum_const_zero] at hm
    have hl := (abs_le.mp hn'').2
    have hg : 0 < (n:ℝ) := by exact_mod_cast hn'
    linarith only [hl,hm,mul_pos hg he]

include P cover hz in
theorem recover_signed (ht : 0 ≤ t) (e : Menu K ↪ ℕ) {u : ℕ → Triple}
    (hu : signed u (tape C z t e)) :
    pooled (grow u) ↔ ∃ κ : ℝ, κ ≠ 0 ∧ weakNormalization C κ :=
  recover_totals P cover hz ht e (signed_totals.mp hu)

#print axioms XuGap.StressNoise.pooled
#print axioms XuGap.StressNoise.pool_lower
#print axioms XuGap.StressNoise.recover_totals
#print axioms XuGap.StressNoise.recover_signed

end XuGap.StressNoise
