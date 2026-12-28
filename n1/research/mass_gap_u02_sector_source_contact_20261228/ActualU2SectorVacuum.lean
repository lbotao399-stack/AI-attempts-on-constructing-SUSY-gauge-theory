import XuGap.ActualU2AxialPhase
namespace XuGap.ActualU2SectorVacuum
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2SectorProjection ActualU2AxialPhase
variable {n:ℕ} [NeZero n]
theorem vacuum_axial_phase (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (α:ℝ) :
    vacuum U 0=Complex.exp (Complex.I*(α:ℂ)*(nativeSector U:ℂ))*vacuum U 0 := by
  let f:Fin 0→Fin (slotCount n)→ℂ:=fun j=>Fin.elim0 j
  have hh:=axial_all_source_law β U h α 0 f
  have hf : (fun j=>f j ᵥ* orderedMatrix (axialPhase β U h α))=f := Subsingleton.elim _ _
  rw [hf] at hh
  simpa [vacuum,pfaffianOrdered,majoranaMatrix,massive] using hh

theorem vacuum_zero_nonzero_sector (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hz:nativeSector U≠0) : vacuum U 0=0 := by
  let α:ℝ:=Real.pi/(nativeSector U:ℝ)
  have hν : (nativeSector U:ℂ)≠0 := by exact_mod_cast hz
  have hh:=vacuum_axial_phase β U h α
  have he : Complex.I*(α:ℂ)*(nativeSector U:ℂ)=Real.pi*Complex.I := by
    dsimp [α]
    push_cast
    field_simp
    ring
  rw [he,Complex.exp_pi_mul_I] at hh
  linear_combination hh/2
#print axioms vacuum_axial_phase
#print axioms vacuum_zero_nonzero_sector
end
end XuGap.ActualU2SectorVacuum
