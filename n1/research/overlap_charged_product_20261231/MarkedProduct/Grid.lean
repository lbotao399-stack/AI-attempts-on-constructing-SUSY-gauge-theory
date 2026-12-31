import MarkedProduct.Tiers
import ChargedWave.Sample

/-! One sampling grid, with the actual signed even factor from every charged block. -/

noncomputable section

open Filter Topology Set Function
open MeasureTheory
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning ChargedWave

namespace MarkedProduct

def grid (r : Rates) (a h : ℝ) (s : ℕ → ℕ → ℕ → Step)
    (β : ℕ → ℕ → ℕ → ℝ) : Chart := ⟨tier a h r.L,s,β⟩

def signed (l : Chart) (i N : ℕ) (j : ℕ) := (l.step i N j).even

theorem weight_eq (l : Chart) (m i N : ℕ) :
    weight (l.step i N) (l.tier m) Step.even = first (signed l i N) (l.tier m) := rfl

variable {tr : Trajectory} {R : Renormalization tr} {n : Names} {f g : Test}
  {h : ℝ} {l : Chart} {m i N : ℕ}

theorem scalar_abs (u : ℝ) :
    scalar R n f g h m i N |u| = scalar R n f g h m i N u := by
  rcases abs_choice u with t|t
  · rw [t]
  · rw [t]
    simp only [scalar, evenMode, Complex.ofReal_neg, neg_smul, map_neg, LinearMap.neg_apply,
      neg_neg]

theorem grid_read :
    scalar R n f g h m i N |first (signed l i N) (l.tier m)| =
      (finite R n f g h l m i N).plus := by
  rw [scalar_abs, sum_forward, weight_eq]

def Realized (r : Rates) (l : Chart) (m i N : ℕ) : Prop :=
  Witness r (signed l i N) (l.beta i N) (l.tier m) N

end MarkedProduct

#print axioms MarkedProduct.weight_eq
#print axioms MarkedProduct.scalar_abs
#print axioms MarkedProduct.grid_read
