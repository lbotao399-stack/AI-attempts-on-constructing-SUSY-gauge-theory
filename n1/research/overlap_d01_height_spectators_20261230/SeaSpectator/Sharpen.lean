import SeaWidths.Application

/-! A polynomial test for a strict half-line, built without any choice of eigenvectors. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSpectator

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra

def step (x : ℝ) := x * (3-x^2) / 2

def ladder (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => step (ladder x n)

theorem advance {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : x ≤ step x ∧ step x ≤ 1 := by
  constructor
  · unfold step
    nlinarith [mul_nonneg hx (sub_nonneg.mpr
      (show x^2 ≤ 1 by nlinarith [mul_nonneg hx (sub_nonneg.mpr hu)]))]
  · unfold step
    linarith only [mul_nonneg (sq_nonneg (1-x)) (by linarith : 0 ≤ x+2)]

theorem bracket_step {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    x ≤ ladder x n ∧ ladder x n ≤ 1 := by
  induction n with
  | zero => exact ⟨le_rfl,hu⟩
  | succ n ih =>
    have h := advance (hx.trans ih.1) ih.2
    exact ⟨ih.1.trans h.1,h.2⟩

theorem ladder_up {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    Tendsto (ladder x) atTop (𝓝 1) := by
  have ho : Monotone (ladder x) := monotone_nat_of_le_succ fun n =>
    (advance (hx.le.trans (bracket_step hx.le hu n).1) (bracket_step hx.le hu n).2).1
  have hb : BddAbove (Set.range (ladder x)) := ⟨1,by
    rintro y ⟨n,rfl⟩
    exact (bracket_step hx.le hu n).2⟩
  let b := ⨆ n, ladder x n
  have hl : Tendsto (ladder x) atTop (𝓝 b) := tendsto_atTop_ciSup ho hb
  have hp : 0 < b := hx.trans_le (le_ciSup hb (0:ℕ))
  have hs : Continuous step := by unfold step; fun_prop
  have ht : step b = b := tendsto_nhds_unique
    ((hs.tendsto b).comp hl) (hl.comp (tendsto_add_atTop_nat 1))
  unfold step at ht
  have he : b*(1-b^2) = 0 := by linarith
  have hz := (mul_eq_zero.mp he).resolve_left hp.ne'
  have he' : b = 1 := by nlinarith
  exact he' ▸ hl

theorem ladder_neg (x : ℝ) (n : ℕ) : ladder (-x) n = -ladder x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ladder,ladder,ih]; unfold step; ring

#print axioms XuGap.SeaSpectator.step
#print axioms XuGap.SeaSpectator.ladder
#print axioms XuGap.SeaSpectator.advance
#print axioms XuGap.SeaSpectator.bracket_step
#print axioms XuGap.SeaSpectator.ladder_up
#print axioms XuGap.SeaSpectator.ladder_neg

end XuGap.SeaSpectator
