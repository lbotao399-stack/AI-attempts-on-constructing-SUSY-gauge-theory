import ThermalWords.Cells
import PairedWords.Crop
import PairedWords.Patch

/-! A full upper half controls links internal to that half, including the ends of each outgoing step in the relevant ball. -/
noncomputable section
namespace BoundaryWords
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
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}

def inner (a : Fin 4) (k : ℕ) (x : Site n) : Prop :=
  n/2 + (k+1) ≤ (coord x a).val ∧ (coord x a).val + (k+1) < n

theorem inner_step (b : inner a (k+1) x) (h : oneHop x y) : inner a k y := by
  unfold inner at *
  rcases h with rfl | ⟨μ,rfl | h⟩
  · omega
  · by_cases e : μ = a
    · subst μ
      rw [forward_val]
      split <;> omega
    · rw [advance_coord_other _ _ _ e]
      omega
  · subst x
    by_cases e : μ = a
    · subst μ
      rw [forward_val] at b
      split at b <;> omega
    · rw [advance_coord_other _ _ _ e] at b
      omega

theorem inner_reach (b : inner a k x) (h : reaches k x y) : inner a 0 y := by
  induction k generalizing x with
  | zero =>
    change x = y at h
    exact h ▸ b
  | succ k ih =>
    obtain ⟨z,e,t⟩ := h
    exact ih (inner_step b e) t

theorem controlled (b : inner a k x) (h : OnLinks (upper a) U V) : sameBall k x U V := by
  intro y e μ
  have c := inner_reach b e
  unfold inner at c
  refine h y ?_ μ ?_
  · change ¬low a y
    unfold low
    omega
  · change ¬low a (advance y μ)
    unfold low
    by_cases t : μ = a
    · subst μ
      rw [forward_val]
      split <;> omega
    · rw [advance_coord_other _ _ _ t]
      omega

#print axioms BoundaryWords.inner
#print axioms BoundaryWords.inner_step
#print axioms BoundaryWords.inner_reach
#print axioms BoundaryWords.controlled

end BoundaryWords
end
