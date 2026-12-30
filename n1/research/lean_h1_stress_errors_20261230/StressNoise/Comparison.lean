import StressNoise.Tape

/-! A compact fit controls the exact trace test by a constant which does not depend on either the radius or the selected pair. -/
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

theorem gain_one {k : ℝ} (hk : 0 ≤ k) : 1 ≤ gain k := by
  unfold gain
  nlinarith [sq_nonneg k]

theorem bound_by_target {p : Curve} {k b : ℝ} (hk : 0 ≤ k)
    (hb : b ≤ 1) (hb' : ∀ x : ℝ, b ≤ quad p x) :
    b ≤ gain k * target k p := by
  apply (div_le_iff₀' (gain_pos hk)).mp
  obtain ⟨x,_,hx⟩ := realized p hk
  unfold target clamp
  refine le_min ((div_le_iff₀ (gain_pos hk)).mpr ?_) (le_max_of_le_right ?_)
  · rw [one_mul]
    exact hb.trans (gain_one hk)
  · rw [hx]
    exact div_le_div_of_nonneg_right (hb' x) (gain_pos hk).le

theorem hit_zero {p : Curve} {k x : ℝ} (hx : |x| ≤ k) (he : quad p x = 0) :
    target k p = 0 := by
  have hk := (abs_nonneg _).trans hx
  have h : lowest p k ≤ 0 := (lowest_le p hx).trans_eq he
  rw [target,clamp,max_eq_left (div_nonpos_of_nonpos_of_nonneg h (gain_pos hk).le),
    min_eq_right zero_le_one]

theorem mean_mono {w z : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hw : ∀ n, 0 ≤ w n) (h : ∀ n, w n ≤ K * z n) (hz : lowMean z) :
    lowMean w := by
  intro ε he N
  obtain ⟨n,hn,hs⟩ := hz (ε / K) (div_pos he hK) N
  refine ⟨n,hn,?_⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => hw _)]
  refine (Finset.sum_le_sum (s:=Finset.range n) (fun i _ => h i)).trans_lt ?_
  rw [← Finset.mul_sum,← lt_div_iff₀' hK,mul_div_assoc]
  exact (le_abs_self _).trans_lt hs

include P in
theorem dominates (ht : 0 ≤ t) (e : Menu K ↪ ℕ) {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    traceLoss C z t e n ≤ gain k * target k (tape C z t e n) :=
  bound_by_target hk (trace_bounds P ht e n).2 (trace_lower P ht e n)

#print axioms XuGap.StressNoise.gain_one
#print axioms XuGap.StressNoise.bound_by_target
#print axioms XuGap.StressNoise.hit_zero
#print axioms XuGap.StressNoise.mean_mono
#print axioms XuGap.StressNoise.dominates

end XuGap.StressNoise
