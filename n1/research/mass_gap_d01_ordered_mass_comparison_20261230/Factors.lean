import OrderedMass.Comparisons
import OrderedMass.Boxes
import LatticeDag.Ordered.Mean

/-! The two observable endpoints use the exact order map and the distinct scalar subtractions. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N : ℕ}
variable {z y : ℕ → ℕ → Label → Test → ℂ} {w : Word} {d K : ℝ}
open LatticeDag.Ordered
variable {R' : Renormalization tr} {z' : Subtraction} {𝓥 : Finset Label}
variable {k r r' : ℕ} {δ M η : ℝ}

def operator (R : Renormalization tr) (z : Subtraction) (i N : ℕ) (p : Mark)
    (U : Config (tr.size i N)) : Obs (tr.size i N) :=
  LatticeDag.Ordered.order (R.smear i N p.1 p.2 U) - algebraMap ℂ _ (z i N p.1 p.2)

def product (R : Renormalization tr) (z : Subtraction) (i N : ℕ) (w : Word) :
    Config (tr.size i N) → Obs (tr.size i N) :=
  (w.map (operator R z i N)).prod

theorem operator_good (R : Renormalization tr) (z : Subtraction) (i N : ℕ) (p : Mark) :
    operator R z i N p ∈ Compact.Good (tr.size i N) :=
  (Compact.Good _).sub_mem (good_order (good_smear R i N _ _)) (good_const _)

theorem ordered_good (R : Renormalization tr) (z : Subtraction) (i N : ℕ) (w : Word) :
    product R z i N w ∈ Compact.Good (tr.size i N) :=
  product_good (operator_good R z i N) w

theorem product_expect (R : Renormalization tr) (z : Subtraction) (i N : ℕ) (w : Word) :
    wordO R z i N w = expect (tr.β i N) (tr.m i N) (product R z i N w) := by
  unfold wordO product
  congr 1
  funext U
  rw [list_eval]
  rfl

def WordTest (R : Renormalization tr) (z : Subtraction) (D : Notes tr)
    (i N : ℕ) (w : Word) (a : ℝ) : Prop :=
  Control (tr.β i N) (tr.m i N) a (product D.R D.z i N w) (product R z i N w)

theorem finite_comparison {a : ℝ} (h : WordTest R z D i N w a) :
    ‖wordO R z i N w - wordO D.R D.z i N w‖ ≤ 2*a := by
  rw [product_expect, product_expect]
  exact controlled h

#print axioms OrderedMass.operator
#print axioms OrderedMass.product
#print axioms OrderedMass.operator_good
#print axioms OrderedMass.ordered_good
#print axioms OrderedMass.product_expect
#print axioms OrderedMass.WordTest
#print axioms OrderedMass.finite_comparison

end OrderedMass
end
