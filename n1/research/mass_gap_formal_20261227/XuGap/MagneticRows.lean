import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A positive total on pairs with disjoint supports

The profile weights may vary across configurations. The set of
discarded pairs is fixed. The discarded part only needs an upper
bound. No positive lower bound for an individual pair is used.
-/
noncomputable section
open Finset
namespace XuGap
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

def outsidePairs (bad : I → Finset I) (v : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ (bad i)ᶜ, v i j

def pairMinor (t : I → ℝ) (u : I → I → ℝ) (i j : I) : ℝ :=
  t i * t j - u i j

structure MagneticRows (bad : I → Finset I) (t : I → ℝ) (u : I → I → ℝ) : Prop where
  positive : ∀ i, 0 ≤ t i
  mass : 7/4 ≤ ∑ i, t i
  localMass : ∀ i, ∑ j ∈ bad i, t j ≤ 1/4
  overlap : ∀ i j, 0 ≤ u i j
  bessel : ∀ i, ∑ j, u i j ≤ t i

variable {bad : I → Finset I} {t : I → ℝ} {u : I → I → ℝ} (h : MagneticRows bad t u)

include h

theorem MagneticRows.row (i : I) :
    t i * (1/2) ≤ ∑ j ∈ (bad i)ᶜ, pairMinor t u i j := by
  have ht : 3/2 ≤ ∑ j ∈ (bad i)ᶜ, t j := by
    linarith only [h.mass,h.localMass i,sum_add_sum_compl (bad i) t]
  have hu : ∑ j ∈ (bad i)ᶜ, u i j ≤ t i :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => h.overlap i j)).trans
      (h.bessel i)
  simp only [pairMinor,sum_sub_distrib,← mul_sum]
  linarith only [hu,mul_le_mul_of_nonneg_left ht (h.positive i)]

theorem MagneticRows.separated : 7/8 ≤ outsidePairs bad (pairMinor t u) := by
  apply le_trans _ (sum_le_sum (s := univ) (fun i _ => h.row i))
  rw [← sum_mul]
  linarith only [h.mass]

#print axioms XuGap.MagneticRows.row
#print axioms XuGap.MagneticRows.separated
end XuGap
