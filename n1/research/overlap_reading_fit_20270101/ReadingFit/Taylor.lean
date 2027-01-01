import ReadingFit.Entries
import ReadingFit.Letters
import ReadingFit.Puncture

/-! Taylor tables with ordinary monomials and divided symbol derivatives. List order is the one used for profile derivatives in the field nodes. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
namespace ReadingFit

def partials : List (Fin 4) → (Vector4 → ℂ) → Vector4 → ℂ
  | [], f, p => f p
  | μ::l, f, p => deriv (fun t => partials l f (p + axis μ t)) 0

def multiFact (b : Multi) : ℂ := ∏ μ, ((b μ).factorial : ℂ)
def coeffs (F : Vector4 → SpinMat) : Symbol :=
  fun b i k => partials (indices b) (fun p => F p i k) 0 / multiFact b

def first (μ : Fin 4) : Multi := fun ν => if ν = μ then 1 else 0

theorem first_order (μ : Fin 4) : mass (first μ) = 1 := by simp [first,mass]

theorem first_list (μ : Fin 4) : indices (first μ) = [μ] := by
  fin_cases μ <;> simp [first,indices]

theorem first_fact (μ : Fin 4) : multiFact (first μ) = 1 := by
  apply Finset.prod_eq_one
  intro ν _
  by_cases e : ν = μ <;> simp [first,e]

theorem value_coeff (F : Vector4 → SpinMat) (i k : Fin 4) :
    coeffs F 0 i k = F 0 i k := by
  simp [coeffs,indices,partials,multiFact]

theorem one_coeff (F : Vector4 → SpinMat) (μ i k : Fin 4) :
    coeffs F (first μ) i k = deriv (fun t => F (axis μ t) i k) 0 := by
  simp [coeffs,first_list,partials,first_fact]

end ReadingFit

#print axioms ReadingFit.first_order
#print axioms ReadingFit.first_list
#print axioms ReadingFit.first_fact
#print axioms ReadingFit.value_coeff
#print axioms ReadingFit.one_coeff
