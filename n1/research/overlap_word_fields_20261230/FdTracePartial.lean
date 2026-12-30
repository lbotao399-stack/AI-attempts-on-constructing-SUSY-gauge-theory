import FdTraceGrid

/-!
# Uniform control of coordinate partial derivatives of every order
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory}

theorem grid_derivative (g : SchwartzMap (Fin 3 → ℝ) ℂ) (x : Fin 3 → ℝ)
    {n : ℕ} (a : Fin n → Fin 3) :
    ‖iteratedFDeriv ℝ n g x (fun i => Pi.single (a i) (1 : ℝ))‖ ≤
      ‖iteratedFDeriv ℝ n g x‖ := by
  simpa only [Pi.norm_single,norm_one,Finset.prod_const_one,mul_one] using
    (iteratedFDeriv ℝ n g x).le_opNorm (fun i => Pi.single (a i) (1 : ℝ))

def gridMax (j : ℕ) (g : SchwartzMap (Fin 3 → ℝ) ℂ) : ℝ :=
  (Finset.Iic (6,j)).sup (schwartzSeminormFamily ℂ (Fin 3 → ℝ) ℂ) g

theorem grid_partial (g : SchwartzMap (Fin 3 → ℝ) ℂ) (x : Fin 3 → ℝ)
    {j n : ℕ} (h : n ≤ j) (a : Fin n → Fin 3) :
    (2 * (1 + ‖x‖))^6 * ‖iteratedFDeriv ℝ n g x (fun i => Pi.single (a i) (1 : ℝ))‖ ≤
      4096 * gridMax j g := by
  rw [mul_pow,mul_assoc]
  have b := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (6,j))
    (k := 6) (n := n) le_rfl h g x
  refine le_trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (grid_derivative g x a) (by positivity)).trans b) (by positivity)) ?_
  change 2^6 * (2^6 * gridMax j g) ≤ _
  rw [← mul_assoc]
  norm_num

#print axioms FieldReconstruction.grid_derivative
#print axioms FieldReconstruction.gridMax
#print axioms FieldReconstruction.grid_partial
end FieldReconstruction
