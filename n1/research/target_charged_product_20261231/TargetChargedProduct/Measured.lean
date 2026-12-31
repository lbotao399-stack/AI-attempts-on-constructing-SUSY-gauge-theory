import TargetChargedProduct.Labels
import TargetWindowComparison.FiniteRoot

/-! The charged comparisons now use the physical column on both legs. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {j : (Field → ℂ) →ₗ[ℂ] V}

variable {S : Schedule} (Y : Selection S) {T : Sequence} {o' : Ops Label}

def Selection.single (p : ℕ) (r : IJ) (n : ℕ) : Word Label :=
  word (Y.pair idLabel r n) (tests Y.scales n (Chart.pairChart.profile p))

def Selection.doubled (o' : Ops Label) (p : ℕ) (r t : IJ) (i : ℕ × ℕ) : Word Label :=
  word (extended o' (Y.pair idLabel r i.2) (Y.pair idLabel t i.2))
    (echoTests (gap Y.scales 2 i.1 i.2) (pack Y.scales i.2 (hi p)) (pack Y.scales i.2 (lo p)))

theorem first_word (p : ℕ) (r : IJ) : labelPair Y.run p r = Y.single p r := by
  funext n
  rw [labelPair,pair_eq]
  rfl

theorem second_word (o' : Ops Label) (p : ℕ) (r t : IJ) :
    labelCross o' Y.run p r t = Y.doubled o' p r t := by
  funext i
  rw [labelCross,← mixed_labels,pair_eq,pair_eq]
  rfl

structure Readings (T : Sequence) (o' : Ops Label) {S : Schedule} (Y : Selection S)
    (p : ℕ) (A : Array2) : Prop where
  one : ∀ r, Reads T atTop (Y.single p r) (A r)
  two : ∀ r t, Reads T stages (Y.doubled o' p r t) (separate A r t)

theorem readings {p : ℕ} {A : Array2} (h : Readings T o' Y p A) :
    FinitePlane T o' Y.run p A := by
  constructor
  · intro r
    rw [first_word]
    exact h.one r
  · intro r t
    rw [second_word]
    exact h.two r t

end
end TargetReconstruction.ShortTest.Charged
