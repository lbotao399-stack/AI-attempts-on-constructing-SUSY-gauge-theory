import SeaSquare.Bound
import SeaSquare.Path

/-! Only four low slots can spend the full variation price on the retained band. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
theorem change_cost {v : ℝ → ℂ} {t A C H : ℝ} (q : PathBound t A C v)
    (h : C ≤ H) : PathBound t A H v :=
  ⟨q.nn,q.cost.trans h,q.size,fun n l s x u =>
    (q.walk n l s x u).trans (mul_le_mul_of_nonneg_right h q.nn)⟩

theorem zero_cost {v : ℝ → ℂ} {t C H : ℝ} (q : PathBound t 0 C v)
    (h : 0 ≤ H) : PathBound t 0 H v :=
  ⟨le_rfl,h,q.size,fun n l s x u =>
    (q.walk n l s x u).trans_eq (by ring)⟩

variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {t b : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b)
include ht hu hb in
theorem band_path (f : Fin (2*(d+2)) → Row r.geometry.n)
    (p : Profile U (2*(d+2))) (h : p ∈ band r U b (d+2) d) :
    PathBound t (rawK r U f p t) (1+surcharge d t b) (atom r U f p) := by
  have pos := add_nonneg zero_le_one (surcharge_nn d ht.le hb)
  by_cases a : gaugeDensity r.beta U = 0
  · exact blank (rawK_nn r U ht hu f p) pos (fun _ => by simp [atom,a])
  have z := packet_path r U ht hu f p a
  by_cases q : majorant (tollK t) (d+2) f p = 0
  · rw [rawK,q,mul_zero] at z ⊢
    exact zero_cost z pos
  have v := even_gate (high b) (Q:=tollK t)
    (fun _ _ _ _ ne => if_neg ne) d f p q (Finset.mem_filter.mp h).2
  exact change_cost z (add_le_add le_rfl (charge_le (show Active r.beta U t from
    ⟨a,ht,hu⟩) hb p v))

#print axioms XuGap.SeaSquare.change_cost
#print axioms XuGap.SeaSquare.zero_cost
#print axioms XuGap.SeaSquare.band_path

end XuGap.SeaSquare
