import LiftTest

/-! A nonzero period obstructs a uniformly small fundamental plaquette
on every sign lift of a fixed supported field, on this same lattice. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem active_lift_face (b : Faces N) (l : Label) (h : Labelled b l)
    (ne : l ≠ (false,false,false,false,false,false)) (z : Signs N) :
    ∃ x i j, i ≠ j ∧ changeFaces b z x i j = true := by
  by_contra! none
  have vanish (i j : Axis) (e : i ≠ j) : period (changeFaces b z) 0 i j = 0 := by
    simp [period,fun y => none y i j e]
  apply ne
  apply bits_injective
  change sheetBits (form l) = sheetBits (form (false,false,false,false,false,false))
  rw [← every_slice b l h 0,← periods_change b z 0,periods,
    vanish 0 1 (by decide),vanish 0 2 (by decide),vanish 0 3 (by decide),
    vanish 1 2 (by decide),vanish 1 3 (by decide),vanish 2 3 (by decide)]
  rfl

theorem fundamental_reverse_bound (A : Op F) (h : ‖-A - 1‖ ≤ (1/120:ℝ)) :
    (2:ℝ) - 1/120 ≤ ‖A - 1‖ := by
  have tri := norm_add_le (A-1) (-A-1)
  have chord : A-1 + (-A-1) = -((2:ℝ) • (1 : Op F)) := by
    rw [two_smul]
    abel
  rw [chord,norm_neg,norm_smul,norm_one,mul_one,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at tri
  exact sub_le_iff_le_add.mpr (tri.trans (add_le_add le_rfl h))

theorem fundamental_obstruction (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (ne : l ≠ (false,false,false,false,false,false)) (U : Bkg N)
    (hu : U ∈ tsupport (gaugeDensity β b)) (z : Signs N) :
    ∃ x i j, i ≠ j ∧ (2:ℝ) - 1/120 ≤
      ‖fund (travel (flipLinks U z) x (square i j)) - 1‖ := by
  obtain ⟨x,i,j,ij,bit⟩ := active_lift_face b l h ne z
  have cap := gauge_support_cap β _ (change_symmetric b h.1 z) _
    ((change_support β b z U).mpr hu) x i j ij
  rw [corrected_sign,if_pos bit] at cap
  exact ⟨x,i,j,ij,fundamental_reverse_bound _ cap⟩

theorem odd_fundamental_obstruction (β : ℝ) (b : Faces N) (l : Label)
    (h : Labelled b l) (odd : fluxParity l = true) (U : Bkg N)
    (hu : U ∈ tsupport (gaugeDensity β b)) (z : Signs N) :
    ∃ x i j, i ≠ j ∧ (2:ℝ) - 1/120 ≤
      ‖fund (travel (flipLinks U z) x (square i j)) - 1‖ := by
  have ne : l ≠ (false,false,false,false,false,false) := by
    rintro rfl
    contradiction
  exact fundamental_obstruction β b l h ne U hu z

theorem odd_no_fundamental_cap (β : ℝ) (b : Faces N) (l : Label)
    (h : Labelled b l) (odd : fluxParity l = true) (U : Bkg N)
    (hu : U ∈ tsupport (gaugeDensity β b)) (z : Signs N) :
    ¬ ∀ x i j, i ≠ j →
      ‖fund (travel (flipLinks U z) x (square i j)) - 1‖ ≤ (1/120:ℝ) := by
  intro cap
  obtain ⟨x,i,j,ij,lower⟩ := odd_fundamental_obstruction β b l h odd U hu z
  have bad := lower.trans (cap x i j ij)
  norm_num at bad

#print axioms active_lift_face
#print axioms fundamental_reverse_bound
#print axioms fundamental_obstruction
#print axioms odd_fundamental_obstruction
#print axioms odd_no_fundamental_cap
end Actual1655.EvenFlux
