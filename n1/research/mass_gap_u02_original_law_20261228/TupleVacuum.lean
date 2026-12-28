import XuGap.TupleOverlap
import XuGap.TupleWord
import XuGap.SourceHierarchy

/-!
# The original sign and the entire undivided integrand

All real masses use the same ordered coefficient. The sign statement
uses the path from mass one to zero on a positive even side.
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n k : ℕ} [NeZero n] {β : ℝ}

theorem tupleConfig_word (U : BoxGauge n) (h : XuGap.gaugeDensity β U ≠ 0)
    (m : ℝ) (f : Fin k → Slot n → ℂ) :
    fieldWord (tupleConfig n U) m k f =
    rowCoefficient (XuGap.majoranaMatrix U m) (tupleRows f) := by
  rw [fieldWord,tupleConfig_majorana U h,tuple_orderedWord]

theorem tupleConfig_left (U : BoxGauge n) (h : XuGap.gaugeDensity β U ≠ 0)
    (m : ℝ) (f : Fin k → Slot n → ℂ) :
    leftSourceCoefficient (tupleConfig n U) m k f =
      (-1:ℂ)^(k*(k-1)/2) * rowCoefficient (XuGap.majoranaMatrix U m) (tupleRows f) := by
  rw [leftSourceCoefficient,tupleConfig_word U h]

theorem tupleConfig_vacuum (U : BoxGauge n) (h : XuGap.gaugeDensity β U ≠ 0)
    (m : ℝ) : vacuum (tupleConfig n U) m = majoranaPf U m := by
  rw [← fieldWord_empty,tupleConfig_word U h,rowCoefficient_vacuum,majoranaPf]

theorem tupleConfig_weight (U : BoxGauge n) (β m : ℝ) :
    (ActualFiniteSU2OverlapU01.gaugeDensity β (tupleConfig n U) : ℂ) *
      vacuum (tupleConfig n U) m = (XuGap.gaugeDensity β U : ℂ) * majoranaPf U m := by
  rw [tupleConfig_density]
  by_cases h : XuGap.gaugeDensity β U = 0
  · simp [h]
  rw [tupleConfig_vacuum U h]

theorem tupleConfig_insertion (U : BoxGauge n) (β m : ℝ) (f : Fin k → Slot n → ℂ) :
    (ActualFiniteSU2OverlapU01.gaugeDensity β (tupleConfig n U) : ℂ) *
      fieldWord (tupleConfig n U) m k f =
    (XuGap.gaugeDensity β U : ℂ) * rowCoefficient (XuGap.majoranaMatrix U m) (tupleRows f) := by
  rw [tupleConfig_density]
  by_cases h : XuGap.gaugeDensity β U = 0
  · simp [h]
  rw [tupleConfig_word U h]

theorem supported_vacuum (hn : Even n) (V : Config n)
    (hv : ActualFiniteSU2OverlapU01.gaugeDensity β V ≠ 0) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    ((vacuum V m).re : ℂ) = vacuum V m ∧ 0 ≤ (vacuum V m).re ∧
      vacuum V m ^ 2 = (massive V m).det ∧ (0 < m → 0 < (vacuum V m).re) := by
  obtain ⟨U,rfl⟩ := (tupleConfig_bijective n).2 V
  rw [tupleConfig_density] at hv
  have hg := gaugeRegion_mem hv
  rw [tupleConfig_vacuum U hv,tupleConfig_massive U hv,tupleOp,det_reindexAlgEquiv]
  exact ⟨majoranaPf_real _ _,majoranaPf_nonneg hn hg hm,majoranaPf_square hn hg hm,
    fun h => majoranaPf_pos_mass hn hg ⟨h,hm.2⟩⟩

end XuGap

#print axioms XuGap.tupleConfig_word
#print axioms XuGap.tupleConfig_left
#print axioms XuGap.tupleConfig_vacuum
#print axioms XuGap.tupleConfig_weight
#print axioms XuGap.tupleConfig_insertion
#print axioms XuGap.supported_vacuum
