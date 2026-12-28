import D4Bridge.ColumnBound
import XuGap.ActualCoordinateProjection

/-!
# Native density from the original transfer integral

The two physical cutoffs on the input are different. The low-low plateau
uses one. The short approximation uses two and leaves the output uncut.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i)
    (B : SpaceTest → NativeCutBlocks S e)
    (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
variable (hp : ∀ i, 0 < e i) (U : Ultrafilter ℕ)

/-- The exact region in the original graph measurement hypotheses. -/
def LocalTest (η : ℝ) (a : SpaceTest) : Prop :=
  tsupport ⇑a ⊆ {x : Momentum | |actualTimeProjection x|+‖actualSpaceProjection x‖<η}

theorem small_support (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : SpaceTest, tsupport ⇑a ⊆ ball 0 δ → LocalTest η a := by
  let r (x : Momentum) := |actualTimeProjection x|+‖actualSpaceProjection x‖
  have hr : Continuous r :=
    actualTimeProjection.continuous.abs.add actualSpaceProjection.continuous.norm
  have h : r 0 < η := by simpa [r]
  obtain ⟨δ,hd,hsub⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt hr continuous_const).mem_nhds h)
  exact ⟨δ,hd,fun _ ha => ha.trans hsub⟩

include hp in
theorem plateau_blocks (hr : Tested S e B D) :
    ∃ g : SpaceTest, ∀ i, (B g).data 1 1 i = S.cut (e i) * D 1 1 i * S.cut (e i) := by
  obtain ⟨g,hg⟩ := unit_plateau (H := H)
  refine ⟨g,fun i => ?_⟩
  rw [hr]
  simpa only [Nat.cast_one,mul_one] using hg S (e i) (hp i) (D 1 1 i)

include hp in
theorem physical_density (hr : Tested S e B D) (x : Hilbert U S e he)
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) (g : SpaceTest) :
    ∃ a : SpaceTest, LocalTest η a ∧
      ‖(nativeActualLimitBlocks U S e he (B g)).out 2 x -
        (nativeActualLimitBlocks U S e he (B a)).out 2 x‖ < ε := by
  obtain ⟨P,hP,hc⟩ := column_cost S e he B D hr 2
  obtain ⟨δ,hd,hsub⟩ := small_support η hη
  obtain ⟨a,ha,heps⟩ := short_column U S e he hp B (block_add S e he B D hr)
    (block_scale S e he B D hr) P hP (map_zero P) hc (fun l i => D l 2 i)
    (fun f l i => hr f l 2 i) x δ ε hd hε g
  exact ⟨a,hsub a ha,heps⟩

#print axioms XuGap.NativeSchwartz.LocalTest
#print axioms XuGap.NativeSchwartz.small_support
#print axioms XuGap.NativeSchwartz.plateau_blocks
#print axioms XuGap.NativeSchwartz.physical_density
end XuGap.NativeSchwartz
