import Calibration.Test
import Calibration.Schedule

/-! If there is no common scale, one fixed ordered pair produces errors bounded away from zero on all its late visits. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 600000

open XuGap.VacuumStress
open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (cover : pointLabels C) {K : TensorBasis V}
    {z : ℕ → Momentum} (hz : DenseRange z)
variable {t : ℝ}

include P cover hz in
theorem positive_visits (ht : 0 ≤ t) (e : Menu K ↪ ℕ)
    (hf : ¬∃ κ : ℝ, κ ≠ 0 ∧ weakNormalization C κ) :
    ∃ b : Menu K, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, ε ≤ traceLoss C z t e (visit (e b) k) := by
  obtain ⟨i,j,ε,hε,N,hN⟩ := obstruction P cover hz K ht hf
  let b : Menu K := (i,j)
  refine ⟨b,min 1 ε,by positivity,?_⟩
  have clear (a : Test K) : ∀ᶠ k : ℕ in atTop, clearance (z a.2.2.2) < (k:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [eventually_ge_atTop N,clear i,clear j] with k hk hi hj
  have hv := visit_ge (e b) k
  have hv' : (k:ℝ) ≤ visit (e b) k := by exact_mod_cast hv
  have ha : scheduled z e (visit (e b) k) b :=
    ⟨(visit_code (e b) k).symm,hi.trans_le hv',hj.trans_le hv'⟩
  rw [scheduled_eq ha]
  exact min_le_min le_rfl (hN _ (hk.trans hv) _ (hk.trans hv))

include P cover hz in
theorem trace_mean (ht : 0 ≤ t) (e : Menu K ↪ ℕ) :
    lowMean (traceLoss C z t e) ↔ ∃ κ : ℝ, κ ≠ 0 ∧ weakNormalization C κ := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨b,ε,hε,hb⟩ := positive_visits P cover hz ht e hf
    have hp := visit_mass (fun n => (trace_bounds P ht e (z:=z) n).1) hε (e b) hb
    obtain ⟨N,hN⟩ := eventually_atTop.1 hp
    obtain ⟨n,hn,hs⟩ := h (ε / (4*2^(e b))) (by positivity) N
    exact (not_le.mpr hs) ((hN n hn).trans (le_abs_self _))
  · rintro ⟨κ,_,h⟩ ε hε N
    refine ⟨N+1,Nat.le_succ _,?_⟩
    simp only [trace_zero P ht e h,Finset.sum_const_zero,abs_zero]
    positivity

include P cover hz in
theorem trace_perturbed (ht : 0 ≤ t) (e : Menu K ↪ ℕ)
    {w : ℕ → ℝ} (hw : tracks w (traceLoss C z t e)) :
    lowMean w ↔ ∃ κ : ℝ, κ ≠ 0 ∧ weakNormalization C κ :=
  (lowMean_iff hw).trans (trace_mean P cover hz ht e)

#print axioms XuGap.Calibration.positive_visits
#print axioms XuGap.Calibration.trace_mean
#print axioms XuGap.Calibration.trace_perturbed

end XuGap.Calibration
