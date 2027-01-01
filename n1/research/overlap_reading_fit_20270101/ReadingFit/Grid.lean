import ReadingFit.Degree

/-! Four independent Vandermonde inverses on integer sites. They prescribe arbitrary spinor moments on a finite cube of orders. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

open Matrix

abbrev Grid (d : ℕ) := Fin 4 → Fin (d+1)
def nodes (d : ℕ) (i : Fin (d+1)) : ℂ := i.val

theorem nodes_inj (d : ℕ) : Injective (nodes d) := by
  intro i j h
  apply Fin.ext
  exact_mod_cast (show (i.val:ℂ) = j.val from h)

def dualLine (d : ℕ) := (vandermonde (nodes d))⁻¹

theorem one_axis {d : ℕ} (a b : Fin (d+1)) :
    ∑ i, dualLine d a i * nodes d i ^ b.val = if a=b then 1 else 0 := by
  have h : IsUnit (vandermonde (nodes d)).det :=
    isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr (nodes_inj d))
  simpa only [mul_apply,vandermonde_apply,one_apply,dualLine] using
    congrArg (fun A => A a b) (nonsing_inv_mul _ h)

def powers {d : ℕ} (a : Grid d) : Multi := fun μ => (a μ).val
def gridPower {d : ℕ} (a : Multi) (y : Grid d) : ℂ := ∏ μ, nodes d (y μ) ^ a μ
def dualGrid {d : ℕ} (a y : Grid d) : ℂ := ∏ μ, dualLine d (a μ) (y μ)

theorem dual_grid {d : ℕ} (a b : Grid d) :
    ∑ y : Grid d, dualGrid a y * gridPower (powers b) y = if a=b then 1 else 0 := by
  simp only [dualGrid,gridPower,powers,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun μ i => dualLine d (a μ) i * nodes d i ^ (b μ).val)]
  simp only [one_axis, Finset.prod_boole,Finset.mem_univ,true_implies]
  simp [funext_iff]

end ReadingFit

#print axioms ReadingFit.nodes_inj
#print axioms ReadingFit.one_axis
#print axioms ReadingFit.dual_grid
