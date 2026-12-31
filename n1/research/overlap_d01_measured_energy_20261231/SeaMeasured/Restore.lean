import SeaMeasured.Linear
import SeaMeasured.Trace

/-! Restore both physical factors with a fixed optional signed contact. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable (r : FixedRegulator) (U : r.gaugeConfig) {x y t : ℝ}
variable (hu : t ≤ 1) (n : ℕ) (q : ℕ → ℝ) (ord : Monotone q)
variable (start : 0 ≤ q 0) (stop : q n ≤ t)
variable (f : ℝ → ℂ) (z : ℂ) {H : ℝ} (hf : ∀ x ∈ Set.Icc 0 t, ‖f x‖ ≤ H)
def physical (m : ℝ) := scaledAt f m + traceAt r U z m

include hu hf

theorem physical_size {x : ℝ} (hx : x ∈ Set.Icc 0 t) :
    ‖physical r U f z x‖ ≤ H + density r t U * ‖z‖ :=
  (norm_add_le _ _).trans (add_le_add (scaled_size f hu hf hx) (trace_size r U hu z hx))

include ord start stop

theorem physical_path :
    length (physical r U f z) n q ≤
    length f n q + t*H + (density r t U - density r 0 U)*‖z‖ := by
  apply le_trans _ (add_le_add (scaled_var hu f n q ord start stop hf)
    (trace_var r U hu n q ord start stop z))
  unfold SeaChiral.length
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [physical,physical,add_sub_add_comm]
  exact norm_add_le _ _

theorem physical_tuned :
    length (fun x => (factorAt r x : ℂ)*physical r U f z x) n q ≤
      length f n q + (t+increment r 0 t)*H +
      (density r t U - density r 0 U + increment r 0 t * density r t U)*‖z‖ := by
  apply (change_divisor r hu _ n q ord start stop
    (fun _ h => physical_size r U hu f z hf h)).trans
  apply (add_le_add (physical_path r U hu n q ord start stop f z hf) le_rfl).trans
  exact le_of_eq (by ring)

#print axioms XuGap.SeaMeasured.physical
#print axioms XuGap.SeaMeasured.physical_size
#print axioms XuGap.SeaMeasured.physical_path
#print axioms XuGap.SeaMeasured.physical_tuned

end XuGap.SeaMeasured
