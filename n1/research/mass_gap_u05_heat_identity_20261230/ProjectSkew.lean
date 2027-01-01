import ThermalWords.FromContact
import XuGap.PairSymmetry

/-! Antisymmetric projection leaves each alternated pair unchanged. A symmetric defect has zero alternating sum. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {M D T X : Kernel N} {w : Fin k → Fin N}
variable {i j b : Fin N} {a z : ℂ}
open Finset Equiv
variable {r : ℕ}

def skewPart (M : Kernel N) := (1/2:ℂ) • (M - Mᵀ)

theorem skewPart_skew (M : Kernel N) : Skew (skewPart M) := by
  intro i j
  simp only [skewPart,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.transpose_apply]
  ring

theorem symmetric_defect (M : Kernel N) (i j : Fin N) :
    skewPart M i j - M i j = skewPart M j i - M j i := by
  simp only [skewPart,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.transpose_apply]
  ring

theorem symmetric_change (F G : (Fin N → Fin N) → ℂ) (ij : i ≠ j)
    (h : ∀ x, F (x ∘ swap i j) - G (x ∘ swap i j) = F x - G x) :
    alternate F = alternate G := by
  let D := fun x => F x - G x
  have e := reindex_alternate D (swap i j)
  rw [orientation_swap ij,show (fun x => D (x ∘ swap i j)) = D from funext h] at e
  have g : alternate D = 0 := by linear_combination e / 2
  apply sub_eq_zero.mp
  simpa only [alternate,D,mul_sub,Finset.sum_sub_distrib] using g

variable [NeZero N]

def rest (f : Rows N k) (A : Fin r → Kernel N) (j : Fin r) (x : Fin N → Fin N) :=
  singles f x * ∏ l ∈ Finset.univ.erase j, A l (x (first N k l)) (x (second N k l))

theorem rest_fixed (f : Rows N k) (A : Fin r → Kernel N) (h : k + 2*r = N)
    (j : Fin r) (x : Fin N → Fin N) :
    rest f A j (x ∘ swap (first N k j) (second N k j)) = rest f A j x := by
  let ρ := swap (first N k j) (second N k j)
  have t (a : Fin k) : ρ (posAt N a.val) = posAt N a.val :=
    swap_apply_of_ne_of_ne (prefix_first h a j) (prefix_second h a j)
  rw [rest,rest,singles_fixed f ρ t]
  congr 1
  apply prod_congr rfl
  intro l hl
  have u := (mem_erase.mp hl).1
  simp only [Function.comp_apply,swap_apply_of_ne_of_ne ((first_injective h).ne u)
    (first_second h l j),swap_apply_of_ne_of_ne (first_second h j l).symm
    ((second_injective h).ne u)]

#print axioms ThermalWords.skewPart
#print axioms ThermalWords.skewPart_skew
#print axioms ThermalWords.symmetric_defect
#print axioms ThermalWords.symmetric_change
#print axioms ThermalWords.rest
#print axioms ThermalWords.rest_fixed

end ThermalWords
end
