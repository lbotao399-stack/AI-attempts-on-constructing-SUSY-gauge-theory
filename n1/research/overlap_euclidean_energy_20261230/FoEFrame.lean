import FoEClaim
import GoT.Lib.Lorentz

/-!
# A spacelike momentum would have negative energy in some frame
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex
namespace EuclideanEnergy
variable {T : Theory}

open GoT.Lorentz Matrix

theorem axis_time (A : SL2) : 1 ≤ lorentz A axis 0 := by
  have h : mink axis = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mink,axis,Fin.sum_univ_four,EuclideanSpace.single_apply,pauli]
  have u := lorentz_time A axis
  rw [h,mul_one] at u
  have b := congrArg Complex.re u
  simp only [Complex.ofReal_re,Complex.add_re,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re] at b
  have a := lorentz_sq A axis
  have e : axis 0 ^ 2 - spaceSq axis = 1 := by
    simp [axis,spaceSq,EuclideanSpace.single_apply]
  rw [e] at a
  have s : 0 ≤ spaceSq (lorentz A axis) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [Complex.normSq_nonneg (A.1 0 0),Complex.normSq_nonneg (A.1 0 1),
    Complex.normSq_nonneg (A.1 1 0),Complex.normSq_nonneg (A.1 1 1)]

theorem all_frames (p : E4) (h : ∀ A : SL2, 0 ≤ lorentz A p 0) : p ∈ forwardCone := by
  have w := h 1
  rw [lorentz_one] at w
  refine ⟨w,?_⟩
  by_contra! n
  let d := √(spaceSq p) - p 0
  have i : p 0 < √(spaceSq p) := (Real.lt_sqrt w).mpr n
  have j : 0 < d := sub_pos.mpr i
  let q := p + d • axis
  have a : q 0 = √(spaceSq p) := by
    simp [q,axis,d,EuclideanSpace.single_apply]
  have b : spaceSq q = spaceSq p := by simp [q,spaceSq,axis,EuclideanSpace.single_apply]
  have g : q 0 ^ 2 = spaceSq q := by rw [a,b,Real.sq_sqrt ((sq_nonneg _).trans n.le)]
  obtain ⟨A,u⟩ := exists_boost j (show 0 ≤ q 0 by rw [a];positivity) g.ge
    (by rw [g,sub_self];exact sq_pos_of_pos j)
  rw [show q = p + d • axis from rfl,map_add,map_smul] at u
  change lorentz A p 0 + d * lorentz A axis 0 < d at u
  nlinarith [axis_time A,h A]

#print axioms EuclideanEnergy.axis_time
#print axioms EuclideanEnergy.all_frames
end EuclideanEnergy
