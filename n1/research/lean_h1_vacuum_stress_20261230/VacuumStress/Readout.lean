import VacuumStress.Stream
import VacuumStress.Errors

/-! Recognition from one prefix statistic or from binary threshold crossings, with a threshold tending to zero at any rate. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumStress

set_option maxHeartbeats 600000

open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (cover : pointLabels C) {K : TensorBasis V}
    {z : ℕ → Momentum} (hz : DenseRange z)

include P cover hz in
theorem readout (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) (e : Test K ↪ ℕ) :
    lowMean (slot C κ z t e) ↔ weakNormalization C κ := by
  constructor
  · intro h
    by_contra h'
    obtain ⟨δ,hδ,hl⟩ := stream_lower P cover hz ht e h'
    obtain ⟨N,hN⟩ := eventually_atTop.1 hl
    obtain ⟨n,hn,hs⟩ := h δ hδ N
    exact (not_le.mpr hs) ((hN n hn).trans (le_abs_self _))
  · intro h ε hε N
    refine ⟨N+1,Nat.le_succ _,?_⟩
    simp only [slot_zero P h,Finset.sum_const_zero,abs_zero]
    positivity

include P cover hz in
theorem measured (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) (e : Test K ↪ ℕ)
    {w : ℕ → ℝ} (h : tracks w (slot C κ z t e)) :
    lowMean w ↔ weakNormalization C κ :=
  (lowMean_iff h).trans (readout P cover hz κ ht e)

include P cover hz in
theorem corrupted (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) (e : Test K ↪ ℕ)
    {w : ℕ → ℝ} (hw : ∀ n, w n ∈ Icc (0:ℝ) 1)
    {E : Set ℕ} (hE : sparse E) (h : ∀ n, n ∉ E → w n = slot C κ z t e n) :
    lowMean w ↔ weakNormalization C κ :=
  measured P cover hz κ ht e (tracks_sparse hw (slot_bounds κ ht e) hE h)

include P cover hz in
theorem crossings (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) (e : Test K ↪ ℕ)
    {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (hr' : Tendsto r atTop (𝓝 0)) :
    sparse {n | r n < slot C κ z t e n} ↔ weakNormalization C κ := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨i,ε,hε,hi⟩ := witness P cover hz K ht hf
    let E := {n | r n < slot C κ z t e n}
    let w := fun n => if n ∈ E then (1:ℝ) else 0
    have hm : ∀ᶠ k in atTop, 1 ≤ w (visit (e i) k) := by
      obtain ⟨N,hN⟩ := eventually_atTop.1 (hi.and
        (hr'.eventually (gt_mem_nhds (show 0 < min 1 ε by positivity))))
      filter_upwards [eventually_ge_atTop N,tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop (clearance (z i.2.2.2)))] with k hk hc
      have hv := visit_ge (e i) k
      have ha : active z e (visit (e i) k) i :=
        ⟨(visit_code (e i) k).symm,hc.trans_le (by exact_mod_cast hv)⟩
      obtain ⟨hc',hrn⟩ := hN _ (hk.trans hv)
      have he : visit (e i) k ∈ E := by
        change r _ < slot C κ z t e _
        rw [slot_active κ t ha]
        exact hrn.trans_le (min_le_min le_rfl hc')
      exact (if_pos he : w _ = 1).ge
    have hl := visit_mass (w:=w) (fun n => by unfold w; split <;> norm_num)
      zero_lt_one (e i) hm
    let d := (1:ℝ) / (4*2^(e i))
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨n,⟨hn,hl'⟩,hs⟩ := (((eventually_gt_atTop 0).and hl).and (h _ (half_pos hd))).exists
    have hsub : (n:ℝ)*d ≤ n*(d/2) := hl'.trans (by
      simpa only [w,E,Finset.sum_boole] using hs)
    exact (not_le.mpr (mul_lt_mul_of_pos_left (half_lt_self hd) (by exact_mod_cast hn))) hsub
  · intro h ε hε
    have hz' : {n | r n < slot C κ z t e n} = ∅ := by
      ext n
      simp [slot_zero P h,not_lt.mpr (hr n)]
    rw [hz']
    exact Eventually.of_forall fun n => by simp [mul_nonneg (Nat.cast_nonneg n) hε.le]

#print axioms XuGap.VacuumStress.readout
#print axioms XuGap.VacuumStress.measured
#print axioms XuGap.VacuumStress.corrupted
#print axioms XuGap.VacuumStress.crossings

end XuGap.VacuumStress
