import SeaSpectator.Sharpen

/-! Polynomial tests for strict half lines, with the atom at the endpoint excluded. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSpectator

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra

def seed (b c : ℝ) := (b^2-c^2)/(1+b^2)

def strike (x : ℝ) := x * (x+1) / 2

def probe (b : ℝ) (j : ℕ) (c : ℝ) := strike (ladder (seed b c) j)

theorem ladder_zero (j : ℕ) : ladder 0 j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ladder,ih]; norm_num [step]

theorem threshold {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hu : c ≤ 1) :
    Tendsto (fun j => probe b j c) atTop (𝓝 (if c < b then (1:ℝ) else 0)) := by
  have hd : 0 < 1+b^2 := by positivity
  have hs : Continuous strike := by unfold strike; fun_prop
  unfold probe
  split_ifs with he
  · have hp : 0 < seed b c := div_pos (by nlinarith) hd
    have hj : seed b c ≤ 1 := (div_le_iff₀ hd).mpr (by nlinarith)
    simpa [Function.comp_def,show strike 1 = 1 by norm_num [strike]] using
      (hs.tendsto 1).comp (ladder_up hp hj)
  · rcases (le_of_not_gt he).eq_or_lt with h|h
    · subst c
      simp [seed,ladder_zero,strike,tendsto_const_nhds]
    · have hp : 0 < -seed b c := neg_pos.mpr (div_neg_of_neg_of_pos (by nlinarith) hd)
      have hj : -seed b c ≤ 1 := neg_le.mpr (by
        unfold seed
        apply (le_div_iff₀ hd).mpr
        nlinarith)
      have hg := (ladder_up hp hj).neg
      have ht : Tendsto (ladder (seed b c)) atTop (𝓝 (-1)) := by
        simpa [Pi.neg_def, funext (ladder_neg (seed b c))] using hg
      simpa [Function.comp_def,show strike (-1) = 0 by norm_num [strike]] using
        (hs.tendsto (-1)).comp ht

#print axioms XuGap.SeaSpectator.seed
#print axioms XuGap.SeaSpectator.strike
#print axioms XuGap.SeaSpectator.probe
#print axioms XuGap.SeaSpectator.ladder_zero
#print axioms XuGap.SeaSpectator.threshold

end XuGap.SeaSpectator
