import SelectedSector.CellProfiles

/-! The derivative lies in the annulus with radii ℓ/8 and ℓ/4. The unit mass lies in the closed ball of radius ℓ/16. These give a fixed common margin for all axes. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy Metric
open LatticeGap.Xi

variable {δ : ℝ} {q : ℕ}

theorem cell_annulus (ν : Fin 4) :
    tsupport (partialT ν (cellPlateau q)) ⊆
      closedBall (cellCentre q) (smallSide q/4) ∩ (ball (cellCentre q) (smallSide q/8))ᶜ := by
  rw [←support_plateau]
  apply closure_minimal _ ((isClosed_tsupport _).inter isOpen_ball.isClosed_compl)
  intro x hx
  constructor
  · by_contra hn
    have z : (cellPlateau q : E4 → ℂ) =ᶠ[𝓝 x] fun _ => 0 :=
      not_mem_tsupport_iff_eventuallyEq.mp hn
    exact hx (by simp [partialT,SchwartzMap.pderivCLM_apply,z.fderiv_eq])
  · intro h
    have z : (cellPlateau q : E4 → ℂ) =ᶠ[𝓝 x] fun _ => 1 :=
      eventually_of_mem (isOpen_ball.mem_nhds h) fun _ => one_inner q
    exact hx (by simp [partialT,SchwartzMap.pderivCLM_apply,z.fderiv_eq])

theorem cell_inner_box (hd : δ ≤ smallSide q / 16) :
    closedBall (cellCentre q) (smallSide q/4) ⊆ cell (smallSide q) δ 0 := by
  intro x hx μ
  rw [mem_closedBall,dist_eq_norm] at hx
  have h := (PiLp.norm_apply_le (x - cellCentre q) μ).trans hx
  rw [PiLp.sub_apply,Real.norm_eq_abs,abs_le] at h
  change -(smallSide q/4) ≤ x μ - smallSide q/2 ∧ x μ - smallSide q/2 ≤ smallSide q/4 at h
  simp only [Pi.zero_apply,Int.cast_zero,mul_zero,zero_add,mul_one]
  constructor <;> linarith [smallSide_pos q]

theorem cell_apart (hd : δ ≤ smallSide q/16) (ν : Fin 4) (V W : Label) :
    Sep δ (V,partialT ν (cellFlux q).f) (W,(cellFlux q).g) := by
  intro x hx y hy
  have outer := (cell_annulus (q := q) ν hx).2
  rw [mem_compl_iff,mem_ball,not_lt] at outer
  have inner : y ∈ tsupport (cellMassTest q) := hy
  rw [support_mass,mem_closedBall] at inner
  rw [←dist_eq_norm]
  linarith only [hd,inner,outer,dist_triangle x y (cellCentre q)]

#print axioms XuGap.SelectedSector.cell_annulus
#print axioms XuGap.SelectedSector.cell_inner_box
#print axioms XuGap.SelectedSector.cell_apart
end XuGap.SelectedSector
