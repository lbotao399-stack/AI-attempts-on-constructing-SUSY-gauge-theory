import StressReadings.Wall

/-! Exact polarization of a general stress defect, without a symmetry hypothesis on the label. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
open Complex

/-- Four diagonal readings used to determine a matrix element. -/
def probes (X Y : Combo T) : Fin 4 → Combo T :=
  ![X, Y, X + Y, X + I • Y]

theorem compact_probes {X Y : Combo T} (hx : X ∈ cpt T) (hy : Y ∈ cpt T)
    (j : Fin 4) : probes X Y j ∈ cpt T := by
  fin_cases j
  · exact hx
  · exact hy
  · exact (cpt T).add_mem hx hy
  · exact (cpt T).add_mem hx ((cpt T).smul_mem I hy)

/-- The form is conjugate linear in the first argument. No reality is assumed. -/
theorem polarize (F : Sector T) (n : ℕ) (ν : Fin 4) (V : T.L) (h : Test) (X Y : Combo T) :
    2 * ⟪(vec F X : F.H), (defect F.theory n ν V h (vec F Y) : F.H)⟫_ℂ =
    diagonal F n ν V h (X + Y) - I * diagonal F n ν V h (X + I • Y) -
      (1 - I) * (diagonal F n ν V h X + diagonal F n ν V h Y) := by
  simp only [diagonal, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_I]
  ring_nf
  simp only [I_sq, I_pow_three]
  ring

theorem cross_zero (F : Sector T) (n : ℕ) (ν : Fin 4) (V : T.L) (h : Test) (X Y : Combo T)
    (hz : ∀ j, diagonal F n ν V h (probes X Y j) = 0) :
    ⟪(vec F X : F.H), (defect F.theory n ν V h (vec F Y) : F.H)⟫_ℂ = 0 := by
  have e := polarize F n ν V h X Y
  have x : diagonal F n ν V h X = 0 := hz 0
  have y : diagonal F n ν V h Y = 0 := hz 1
  have a : diagonal F n ν V h (X + Y) = 0 := hz 2
  have b : diagonal F n ν V h (X + I • Y) = 0 := hz 3
  simpa [a,b,x,y] using e

#print axioms StressReadings.probes
#print axioms StressReadings.compact_probes
#print axioms StressReadings.polarize
#print axioms StressReadings.cross_zero

end StressReadings
