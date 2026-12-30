import TwistedVacuum.Glue

/-! An oriented plaquette as the relative product of the two paths across it. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]


def route (S : Axes) (U : Config n) (x : Site n) (μ ν : Fin 4) : SU2 :=
  U (x,μ) * glue S x μ (U (advance x μ,ν))

def cell (β : ℝ) (S : Axes) (U : Config n) (x : Site n) (μ ν : Fin 4) : ℝ :=
  face β (route S U x ν μ) (route S U x μ ν)

def density (β : ℝ) (S : Axes) (U : Config n) : ℝ :=
  ∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
    if μ < ν then cell β S U x μ ν else 1

theorem cell_swap (β : ℝ) (S : Axes) (U : Config n) (x : Site n) (μ ν : Fin 4) :
    cell β S U x μ ν = cell β S U x ν μ :=
  face_symm _ _ _

theorem face_as_weight (β : ℝ) (u v : SU2) :
    face β u v = plaquetteWeight β (fundamental (v * u⁻¹)) := by
  rw [← face_right β u⁻¹ u v]
  simp [face]

theorem original_cell (β : ℝ) (U : Config n) (x : Site n) (μ ν : Fin 4) :
    cell β ∅ U x μ ν = plaquetteWeight β (plaquette U x μ ν) := by
  rw [cell, face_as_weight]
  simp only [route, glue_empty, MulAut.one_apply, plaquette, mul_inv_rev,
    fund_mul, fund_inv, mul_assoc]

theorem magnetic_cell (β : ℝ) (U : Config n) (x : Site n) (μ ν : Fin 4) :
    cell β Finset.univ U x μ ν =
      plaquetteWeight β (plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν) := by
  rw [cell,face_as_weight,← plaquette_group_matrix]
  simp only [route,glue_full,MulAut.conj_apply,plaquetteGroup,Magnetic.lift,fold_embed,
    fold_step,twist_embed,twist_step,inv_one,one_mul,mul_one,mul_inv_rev,inv_inv,mul_assoc]

theorem original_density (β : ℝ) (U : Config n) : density β ∅ U = gaugeDensity β U := by
  simp only [density,original_cell,gaugeDensity]

theorem magnetic_density (β : ℝ) (U : Config n) :
    density β Finset.univ U = Magnetic.gaugeDensity β U := by
  simp only [density,magnetic_cell,Magnetic.gaugeDensity]

#print axioms TwistedVacuum.route
#print axioms TwistedVacuum.cell
#print axioms TwistedVacuum.density
#print axioms TwistedVacuum.cell_swap
#print axioms TwistedVacuum.face_as_weight
#print axioms TwistedVacuum.original_cell
#print axioms TwistedVacuum.magnetic_cell
#print axioms TwistedVacuum.original_density
#print axioms TwistedVacuum.magnetic_density

end TwistedVacuum
end
