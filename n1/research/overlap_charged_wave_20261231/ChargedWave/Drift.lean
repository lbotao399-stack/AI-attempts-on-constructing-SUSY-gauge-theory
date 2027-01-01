import ChargedWave.Steps

/-! The even eigenvalue is compared to the running coupling ratio. Only a lower bound on the relative odd product is used. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

def cost (s : ℕ → Step) (q : ℕ) (f : Step → ℝ) :=
  ∑ j ∈ Finset.range q, Real.log (f (s j))

structure Drift (s : ℕ → Step) (q : ℕ) (w C : ℝ) : Prop where
  wp : 0 < w
  ep : ∀ j < q, 0 < (s j).even
  op : ∀ j < q, 0 < (s j).odd
  even : |cost s q Step.even - Real.log w| ≤ C
  odd : cost s q Step.even - C ≤ cost s q Step.odd

variable {s : ℕ → Step} {q : ℕ} {w C : ℝ}

theorem exp_cost {f : Step → ℝ} (pos : ∀ j < q, 0 < f (s j)) :
    Real.exp (cost s q f) = weight s q f := by
  rw [cost, weight, Real.exp_sum]
  exact Finset.prod_congr rfl fun i hi => Real.exp_log (pos _ (Finset.mem_range.mp hi))

theorem even_bounds (v : Drift s q w C) :
    Real.exp (-C) * w ≤ weight s q Step.even ∧
    weight s q Step.even ≤ Real.exp C * w := by
  obtain ⟨l,h⟩ := abs_le.mp v.even
  rw [← exp_cost v.ep, ← Real.exp_log v.wp, ← Real.exp_add, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

theorem odd_floor (v : Drift s q w C) :
    Real.exp (-C) * weight s q Step.even ≤ weight s q Step.odd := by
  rw [← exp_cost v.ep, ← exp_cost v.op, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [v.odd])

end ChargedWave

#print axioms ChargedWave.exp_cost
#print axioms ChargedWave.even_bounds
#print axioms ChargedWave.odd_floor
