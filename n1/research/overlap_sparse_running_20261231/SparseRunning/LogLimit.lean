import SparseRunning.Witness

/-! A genuine nonzero coefficient in the original logarithmic asymptotic passes every finite block test. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory LatticeGap LatticeGap.Xi
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Action LatticeDag.Decay LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open LatticeDag.NameList
namespace SparseRunning

theorem quadratic {a : ℕ → ℂ} {z : ℂ} (p : z ≠ 0)
    (t : Tendsto (fun m : ℕ => ((m : ℂ)^2) * a m) atTop (𝓝 z)) (d : ℕ) : TraceTest d a := by
  have l : Tendsto (fun m : ℕ => (m:ℝ)^2 * ‖a m‖) atTop (𝓝 ‖z‖) := by
    simpa only [norm_mul, norm_pow, Complex.norm_natCast] using t.norm
  have top : Tendsto (fun m : ℕ => (m:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine ⟨blocks_of_limit ?_ d,fun m => p (norm_eq_zero.1 (tendsto_nhds_unique l (killed m 2)))⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine (l.div_atTop top).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact mul_div_cancel_left₀ _ (by positivity : (m:ℝ)^2 ≠ 0)

theorem of_log {P : Programme} {n : Names} (names : Named P n) (run : LogLower P)
    (d : Theory → ℕ) : GridWitness d P := by
  intro s e
  obtain ⟨f,g,o,h⟩ := run s e
  obtain ⟨z,p,l⟩ := h n.φ n.φb (names s).φ (names s).φb
  refine ⟨f,g,o,n.φ,n.φb,(names s).φ,(names s).φb,1,one_pos,quadratic p ?_ _⟩
  apply (l.comp (radius_zero one_pos)).congr'
  refine Eventually.of_forall fun m => ?_
  simp only [Function.comp_apply, observe, radius, Real.log_exp]
  push_cast
  ring

theorem of_running {P : Programme} {n : Names} (names : Named P n) (h : RunningWitness P) :
    ProbeWitness P :=
  of_log names (logLower_of_running h) lengthBound

end SparseRunning

#print axioms SparseRunning.quadratic
#print axioms SparseRunning.of_log
#print axioms SparseRunning.of_running
