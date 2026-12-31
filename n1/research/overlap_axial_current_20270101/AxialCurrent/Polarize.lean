import AxialCurrent.Pencil

/-! Six complex directions separate all coefficients of bidegree (2,1) on the conjugate diagonal. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
namespace AxialCurrent

theorem polarize {V : Type*} [AddCommGroup V] [Module ℂ V] (a r c d s t : V)
    (h : ∀ x y : ℂ, conj x • (x^2 • a + (x*y) • r + y^2 • c) +
      conj y • (x^2 • d + (x*y) • s + y^2 • t) = 0) :
    (a = 0 ∧ r = 0 ∧ c = 0) ∧ d = 0 ∧ s = 0 ∧ t = 0 := by
  have ha : a = 0 := by simpa using h 1 0
  have ht : t = 0 := by simpa using h 0 1
  subst a
  subst t
  have p := h 1 1
  have n := h 1 (-1)
  have i := h 1 I
  have j := h 1 (-I)
  simp [pow_two,smul_add,smul_smul] at p n i j
  have x : r + d = 0 := by linear_combination (norm := module) (1/2:ℂ) • p - (1/2:ℂ) • n
  have y : r - d = 0 := by
    have e : I • (r-d) = 0 := by linear_combination (norm := module) (1/2:ℂ) • i - (1/2:ℂ) • j
    exact (smul_eq_zero.mp e).resolve_left I_ne_zero
  have z : c + s = 0 := by linear_combination (norm := module) (1/2:ℂ) • p + (1/2:ℂ) • n
  have w : -c + s = 0 := by linear_combination (norm := module) (1/2:ℂ) • i + (1/2:ℂ) • j
  refine ⟨⟨rfl,?_,?_⟩,?_,?_,rfl⟩
  · linear_combination (norm := module) (1/2:ℂ) • x + (1/2:ℂ) • y
  · linear_combination (norm := module) (1/2:ℂ) • z - (1/2:ℂ) • w
  · linear_combination (norm := module) (1/2:ℂ) • x - (1/2:ℂ) • y
  · linear_combination (norm := module) (1/2:ℂ) • z + (1/2:ℂ) • w

end AxialCurrent

#print axioms AxialCurrent.polarize
