import XuGap.PairBessel
import XuGap.MagneticPartition

/-!
# Positivity of the polarized pair minor

Row weights agree within each quaternionic pair. There is no
commutativity assumption on the two compressed test functions.
-/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {K X : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [Fintype X]
variable {I : Type} (a : X → K)

def halfRow (x : X) := ‖a x‖^2 / 2

def halfOverlap (x y : X) := ‖⟪a y,a x⟫_ℂ‖^2 / 2

structure PairedRows (a : X → K) (s : Equiv.Perm X) : Prop where
  norm : ∀ y, ‖a (s y)‖ = ‖a y‖
  orthogonal : ∀ y, ⟪a y,a (s y)⟫_ℂ = 0

variable {a} {s : Equiv.Perm X} (h : PairedRows a s)

include h

theorem PairedRows.weighted (x : X) (g : X → ℝ) (hg : ∀ y, 0 ≤ g y)
    (e : ∀ y, g (s y) = g y) :
    ∑ y, g y * halfOverlap a x y ≤ halfRow a x * ∑ y, g y * halfRow a y := by
  let r := fun y => g y * halfOverlap a x y
  have j : ∑ y, (r y + r (s y)) ≤
      ∑ y, (2*halfRow a x) * (g y * halfRow a y) := by
    apply sum_le_sum
    intro y _
    have k := mul_le_mul_of_nonneg_left
      (paired_bessel (h.orthogonal y) (h.norm y) (a x)) (hg y)
    dsimp only [r,halfOverlap,halfRow]
    rw [e]
    linarith only [k]
  rw [sum_add_distrib,Equiv.sum_comp s r,← mul_sum] at j
  change ∑ y, r y ≤ _
  linarith only [j]

theorem PairedRows.minor {f : I → X → ℝ} {i j : I}
    (u : ∀ x, 0 ≤ f i x) (v : ∀ x, 0 ≤ f j x) (e : ∀ y, f j (s y) = f j y) :
    0 ≤ pairMinor (boxWeight f (halfRow a)) (boxOverlap f (halfOverlap a)) i j := by
  apply sub_nonneg.mpr
  rw [boxWeight,sum_mul]
  apply sum_le_sum
  intro x _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.weighted x (f j) v e) (u x)

#print axioms XuGap.PairedRows.weighted
#print axioms XuGap.PairedRows.minor
end XuGap
