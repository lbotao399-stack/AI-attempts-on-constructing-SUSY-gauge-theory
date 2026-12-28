import XuGap.MagneticPartition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Projected four-column frames

Use the actual contracted columns. The identities use no spectral
lower bound for an individual profile compression.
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

def magneticWeight (x : X) := ‖adjoint T (e x)‖^2 / 2

def magneticGramOverlap (x y : X) :=
  ‖⟪adjoint T (e y),adjoint T (e x)⟫_ℂ‖^2 / 2

theorem magnetic_bessel (h : ∀ z, ‖T z‖ ≤ ‖z‖) (x : X) :
    ∑ y, magneticGramOverlap e T x y ≤ magneticWeight e T x := by
  simp only [magneticGramOverlap,magneticWeight,adjoint_inner_left,← sum_div,
    OrthonormalBasis.sum_sq_norm_inner]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h _) _) (by norm_num)

theorem magnetic_trace :
    ∑ x, magneticWeight e T x = (∑ j, ‖T (v j)‖^2) / 2 := by
  have row (x : X) : ‖adjoint T (e x)‖^2 = ∑ j, ‖⟪e x,T (v j)⟫_ℂ‖^2 := by
    rw [← v.sum_sq_norm_inner (adjoint T (e x))]
    exact sum_congr rfl fun j _ => by rw [norm_inner_symm,adjoint_inner_left]
  simp only [magneticWeight,← sum_div,row]
  rw [sum_comm]
  simp only [OrthonormalBasis.sum_sq_norm_inner]

theorem magnetic_rows (h : ∀ z, ‖T z‖ ≤ ‖z‖) (l : ∀ j, 15/16 ≤ ‖T (v j)‖) :
    FrameMass (magneticWeight e T) (magneticGramOverlap e T) where
  positive x := by unfold magneticWeight; positivity
  mass := by
    rw [magnetic_trace e v]
    have a : ∑ _j : Fin 4, ((15:ℝ)/16)^2 ≤ ∑ j, ‖T (v j)‖^2 :=
      sum_le_sum fun j _ => pow_le_pow_left₀ (by norm_num) (l j) _
    norm_num at a
    linarith only [a]
  overlap x y := by unfold magneticGramOverlap; positivity
  bessel := magnetic_bessel e T h

#print axioms XuGap.magnetic_bessel
#print axioms XuGap.magnetic_trace
#print axioms XuGap.magnetic_rows
end XuGap
