import SparseRunning.Selected
import SparseRunning.CommonBlock
import SparseRunning.HighTests

/-! Each inequality is about undivided integrals of the finite interacting theory. Neither the limiting scalar nor a fitted asymptotic coefficient is used in the inequalities. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
namespace SparseRunning

variable {tr : Trajectory} {R : Renormalization tr} (s : Selection R) (z : Shift)
  (V Vb : Label) (f g : Test) (h : ℝ)

def rawBlocks (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m ≥ M, ∃ᶠ i in atTop, ∃ᶠ N in atTop,
    ∀ j : Fin d, ‖determinant s z V Vb f g h (m+j.val) i N‖ <
      ε * normalizer s h (m+j.val) i N

def rawHigh : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ C : ℝ, 0 < C → ∃ m : ℕ, ∃ᶠ i in atTop, ∃ᶠ N in atTop,
    C * ρ ^ m * normalizer s h m i N < ‖determinant s z V Vb f g h m i N‖

theorem block_equiv (d : ℕ) : rawBlocks s z V Vb f g h d ↔ LowTests d (sample s V Vb f g h) := by
  have pos (m i N : ℕ) : 0 < normalizer s h m i N := scale_pos tr h _ _ _
  simp only [rawBlocks, LowTests, compare, mul_lt_mul_iff_of_pos_right (pos _ _ _)]

theorem high_equiv : rawHigh s z V Vb f g h ↔ HighTests (sample s V Vb f g h) := by
  have pos (m i N : ℕ) : 0 < normalizer s h m i N := scale_pos tr h _ _ _
  simp only [rawHigh, HighTests, compare, mul_lt_mul_iff_of_pos_right (pos _ _ _)]

theorem raw_iff (o : TimeOrdered ![f,g]) (d : ℕ) :
    rawBlocks s z V Vb f g h d ∧ rawHigh s z V Vb f g h ↔
    TraceTest d (observe s.S V Vb f g h) := by
  have p := successive s V Vb o h
  rw [block_equiv, high_equiv, high_iff p]
  exact and_congr ⟨recover_blocks p, low_tests p⟩ Iff.rfl

end SparseRunning

#print axioms SparseRunning.block_equiv
#print axioms SparseRunning.high_equiv
#print axioms SparseRunning.raw_iff
