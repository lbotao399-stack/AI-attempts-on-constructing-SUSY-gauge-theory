import XuGap.MagneticBoxes
import XuGap.MagneticFrame

/-!
# The terminal error can be paid after summing the retained profiles

The profiles are fixed before the weak coupling and can have
overlapping discarded neighborhoods.
-/
noncomputable section
open Finset
namespace XuGap
variable {I X : Type} [Fintype I] [Fintype X]
open scoped InnerProductSpace
open ContinuousLinearMap
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : OrthonormalBasis X ℂ H) (v : OrthonormalBasis (Fin 4) ℂ K) (T : K →L[ℂ] H)
variable [DecidableEq I] {bad : I → Finset I} {A D : I → I → ℝ} {ε : ℝ}

def pairCount (bad : I → Finset I) : ℝ :=
  ∑ i, (((bad i)ᶜ : Finset I).card : ℝ)

theorem outsidePairs.error (h : ∀ i j, j ∉ bad i → D i j - A i j ≤ ε) :
    outsidePairs bad D - outsidePairs bad A ≤ pairCount bad * ε := by
  rw [outsidePairs,outsidePairs,pairCount,← sum_sub_distrib,sum_mul]
  apply sum_le_sum
  intro i _
  rw [← sum_sub_distrib]
  have a := sum_le_card_nsmul (bad i)ᶜ (fun j => D i j - A i j) ε
    (fun j hj => h i j (mem_compl.mp hj))
  rwa [nsmul_eq_mul] at a

theorem terminal_pair_sum {f : I → X → ℝ} {B : I → Finset X} {ρ : ℝ}
    (h : ∀ z, ‖T z‖ ≤ ‖z‖) (l : ∀ j, 15/16 ≤ ‖T (v j)‖)
    (g : TestPartition f) (c : CoversDiscarded bad B f)
    (t : ∀ x, magneticWeight e T x ≤ ρ)
    (a : ∀ i, ((B i).card : ℝ)*ρ ≤ 1/4)
    (w : ∀ i j, j ∉ bad i →
      pairMinor (boxWeight f (magneticWeight e T)) (boxOverlap f (magneticGramOverlap e T)) i j -
        A i j ≤ ε)
    (u : pairCount bad * ε ≤ 1/8) :
    3/4 ≤ outsidePairs bad A := by
  have r := (magnetic_rows e v T h l).windows g c t a
  have r' := (outsidePairs.error w).trans u
  linarith only [r,r']

#print axioms XuGap.outsidePairs.error
#print axioms XuGap.terminal_pair_sum
end XuGap
