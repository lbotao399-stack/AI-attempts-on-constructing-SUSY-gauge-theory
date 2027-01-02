import Su2Weighted.Support

/-! Finite one-link differences in the weighted trace ideal, with actual physical row supports. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {t : ℝ}

theorem trace_wilson {Z W : Links n} {e : Link n} (he : Except e Z W)
    {f : Site n → ℝ} (ht : 0 ≤ t) (hp : t ≤ 1/2) (hf : Slope t f) :
    TraceBound (weight (slots f) (slots f) (wilson Z) - weight (slots f) (slots f) (wilson W))
      (384 * ‖Z-W‖) := by
  have hc : (↑(fibers ({e.1,advance e.1 e.2} : Finset (Site n))).card : ℝ) ≤ 24 := by
    rw [fiber_size]
    have hh := Finset.card_insert_le e.1 ({advance e.1 e.2} : Finset (Site n))
    rw [Finset.card_singleton] at hh
    exact_mod_cast (show 12 * ({e.1,advance e.1 e.2} : Finset (Site n)).card ≤ 24 by omega)
  have hb := trace_rows _ _ (by norm_num) hc (wilson_delta Z W ht hp hf) (by
    intro i j hi
    rw [Matrix.sub_apply,entry,entry,wilson_same he i j hi,sub_self])
  exact hb.mono (by linarith)

variable {Z W : Links (n*3)} {e : Link (n*3)} {f : Site (n*3) → ℝ}

theorem trace_avg (he : Except e Z W) (hz : ∀ d, ‖Z d‖ ≤ 2) (hw : ∀ d, ‖W d‖ ≤ 2)
    (ht : 0 ≤ t) (hp : t ≤ 1/16384) (hf : Slope t f) :
    TraceBound (weight (slots (coarse f)) (slots f) (avg Z) -
      weight (slots (coarse f)) (slots f) (avg W)) (49152 * ‖Z-W‖) := by
  have hc : (↑(fibers ({((cells n).symm e.1).1} : Finset (Site n))).card : ℝ) ≤ 12 := by
    rw [fiber_size]
    simp
  have hb := trace_rows _ _ (by norm_num) hc (front_delta hz hw ht hp hf) (by
    intro i j hi
    rw [Matrix.sub_apply,entry,entry,avg_same he i j (by simpa using hi),sub_self])
  exact hb.mono (by linarith)

theorem trace_back (he : Except e Z W) (hz : ∀ d, ‖Z d‖ ≤ 2) (hw : ∀ d, ‖W d‖ ≤ 2)
    (ht : 0 ≤ t) (hp : t ≤ 1/16384) (hf : Slope t f) :
    TraceBound (weight (slots f) (slots (coarse f)) (avg Z)ᵀ -
      weight (slots f) (slots (coarse f)) (avg W)ᵀ) (49152 * ‖Z-W‖) := by
  rw [transpose,transpose,← Matrix.transpose_sub]
  have hh := trace_avg he hz hw ht hp hf.neg
  rw [slots_neg,show coarse (-f) = -coarse f from rfl,slots_neg] at hh
  exact hh.swap

end XuGap.Su2Construction.Weighted
end
