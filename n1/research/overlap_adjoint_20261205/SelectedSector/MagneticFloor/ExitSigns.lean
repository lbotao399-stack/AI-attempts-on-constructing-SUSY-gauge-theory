import SelectedSector.FluxColors

/-! Each exit contributes a minus sign from changing the spin
condition and the indicated entry of the actual adjoint seam.
Absent channels do not appear in the list. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01

def exitPhase (μ : Fin 4) (cs : List (Fin 3)) : ℂ :=
  (cs.map (fun i => -adMatrix (Magnetic.omega μ) i i)).prod

theorem exit_norm (μ : Fin 4) (cs : List (Fin 3)) : ‖exitPhase μ cs‖ = 1 := by
  obtain ⟨v,hv,sign⟩ := flux_diagonal_sign μ
  induction cs with
  | nil => simp [exitPhase]
  | cons i t ih =>
    change ‖-adMatrix (Magnetic.omega μ) i i * exitPhase μ t‖ = 1
    rw [norm_mul,ih,hv,Matrix.diagonal_apply_eq]
    rcases sign i with e|e <;> simp [e]

theorem exit_entry (μ : Fin 4) (i j : Fin 3) :
    -adMatrix (Magnetic.omega μ) i j =
      if i=j then exitPhase μ [i] else 0 := by
  obtain ⟨v,hv,_⟩ := flux_diagonal_sign μ
  by_cases h : i = j
  · subst j; simp [exitPhase]
  · simp [hv,Matrix.diagonal_apply,h]

#print axioms XuGap.SelectedSector.exitPhase
#print axioms XuGap.SelectedSector.exit_norm
#print axioms XuGap.SelectedSector.exit_entry
end XuGap.SelectedSector
