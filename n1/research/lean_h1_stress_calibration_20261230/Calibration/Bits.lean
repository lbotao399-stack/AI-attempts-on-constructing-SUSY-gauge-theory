import Calibration.Frequency

/-! One comparison at each integer radius. Tolerances can decrease arbitrarily quickly to zero. -/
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
theorem bits (ht : 0 ≤ t) (e : Menu K ↪ ℕ) {r : ℕ → ℝ}
    (hr : ∀ n, 0 ≤ r n) (hr' : Tendsto r atTop (𝓝 0)) :
    sparse {n | r n < traceLoss C z t e n} ↔ ∃ κ : ℝ, κ ≠ 0 ∧ weakNormalization C κ := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨b,ε,hε,hb⟩ := positive_visits P cover hz ht e hf
    let E := {n | r n < traceLoss C z t e n}
    let w := fun n => if n ∈ E then (1:ℝ) else 0
    have hm : ∀ᶠ k in atTop, 1 ≤ w (visit (e b) k) := by
      obtain ⟨N,hN⟩ := eventually_atTop.1 (hr'.eventually (gt_mem_nhds hε))
      filter_upwards [hb,eventually_ge_atTop N] with k hk hk'
      have he : visit (e b) k ∈ E := lt_of_lt_of_le
        (hN _ (hk'.trans (visit_ge (e b) k))) hk
      simp only [w,if_pos he,le_refl]
    have hl := visit_mass (w:=w) (fun n => by unfold w; split <;> simp) one_pos (e b) hm
    let d := (1:ℝ) / (4*2^(e b))
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨n,⟨hn,hl'⟩,hs⟩ := (((eventually_gt_atTop 0).and hl).and (h _ (half_pos hd))).exists
    have hsub : (n:ℝ)*d ≤ n*(d/2) := hl'.trans (by
      simpa only [w,E,Finset.sum_boole] using hs)
    exact (not_le.mpr (mul_lt_mul_of_pos_left (half_lt_self hd) (by exact_mod_cast hn))) hsub
  · rintro ⟨κ,_,h⟩ ε hε
    have hz' : {n | r n < traceLoss C z t e n} = ∅ := by
      ext n
      simp [trace_zero P ht e h,not_lt.mpr (hr n)]
    rw [hz']
    exact Eventually.of_forall fun n => by simp [mul_nonneg (Nat.cast_nonneg n) hε.le]

#print axioms XuGap.Calibration.bits

end XuGap.Calibration
