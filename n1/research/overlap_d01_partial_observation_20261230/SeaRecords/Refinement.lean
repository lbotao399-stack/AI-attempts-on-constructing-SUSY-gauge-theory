import SeaRecords.Equivalence
import SeaRecords.Increasing

/-! Increase the information within one fixed residual stage. The limit can be smaller than full height variation. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {m l : MeasurableSpace (Field s × ℝ)}
variable (M : Filtration ℕ (full s))

include hs in
theorem refining (hf : Controlled s f A) (hw : Controlled s w B) :
    Tendsto (fun n => best s f w (M n)) atTop (𝓝 (best s f w (⨆ n, M n))) := by
  haveI := finite hs hf hw
  exact visible_converges M (direction_int hs hf hw) (direction_norm s f w)

include hs in
theorem limit_test (hf : Controlled s f A) (hw : Controlled s w B) :
    Tendsto (fun n => best s f w (M n)) atTop (𝓝 (readTV s f w)) ↔
      scatter s f w (⨆ n, M n) = 0 := by
  have hl : (⨆ n, M n) ≤ full s := iSup_le M.le
  rw [scatter_zero hs hf hw hl,← no_loss hs hf hw hl]
  have h := refining hs M hf hw
  exact ⟨fun h' => tendsto_nhds_unique h h',fun e => e ▸ h⟩

include hs in
theorem exhausts (hf : Controlled s f A) (hw : Controlled s w B)
    (h : Measurable[⨆ n, M n] (direction s f w)) :
    Tendsto (fun n => best s f w (M n)) atTop (𝓝 (readTV s f w)) := by
  have hl : (⨆ n, M n) ≤ full s := iSup_le M.le
  haveI := finite hs hf hw
  rw [limit_test hs M hf hw,scatter_zero hs hf hw hl,mean_fixed hl (direction_int hs hf hw) h]

#print axioms XuGap.SeaRecords.refining
#print axioms XuGap.SeaRecords.limit_test
#print axioms XuGap.SeaRecords.exhausts

end XuGap.SeaRecords
