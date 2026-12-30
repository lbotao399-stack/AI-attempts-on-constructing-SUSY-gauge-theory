import ThermalWords.DirectionalReflection

/-! Specialization to bounded heat diagonals and small complex integrated responses, all at one common resolution. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N k : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open scoped ComplexOrder
variable {d : ℕ} {r : ℝ}

def LoopBound (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᶠ N in atTop,
    ∃ (β' u : ℝ) (d : ℕ), 0 ≤ β' ∧ 0 ≤ u ∧ covers D i N μ W r u d ∧
      (∀ j, (meanGrid D i N μ W β' u j j).re ≤ B) ∧
      ∀ x y, ‖responseGrid D i N μ W β' u d x y‖ ≤ r

theorem scale_resolution {s : ℝ} (P : Config n → Obs n) (β : ℝ) (hr : 0 < r) (h : r ≤ s) :
    resolution β s P ≤ resolution β r P := by
  apply max_le_max le_rfl
  have z := tally_nonneg β P
  have := hr.trans_le h
  exact Real.log_le_log (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_left z hr h))

theorem covers.mono (q : covers D i N μ W r u d) (hr : 0 < r) {s : ℝ} (h : r ≤ s) :
    covers D i N μ W s u d := by
  have e := mul_le_mul_of_nonneg_right h (norm_nonneg (denominatorA tr i N))
  have g := mul_pos hr (norm_pos_iff.mpr (denominatorA_nz tr i N))
  have t (P : Config (tr.size i N) → Obs (tr.size i N))
      (a : resolves (tr.β i N) (r*‖denominatorA tr i N‖) u d P) :
      resolves (tr.β i N) (s*‖denominatorA tr i N‖) u d P :=
    ⟨a.1,a.2.1,(scale_resolution _ _ g e).trans a.2.2.1,
      (scale_resolution _ _ g e).trans a.2.2.2⟩
  exact ⟨t _ q.1,fun x y => t _ (q.2 x y)⟩

#print axioms ThermalWords.LoopBound
#print axioms ThermalWords.scale_resolution
#print axioms ThermalWords.covers.mono

end ThermalWords
end
