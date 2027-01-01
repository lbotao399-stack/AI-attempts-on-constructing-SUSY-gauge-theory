import TargetVacuumContinuation.Spin

/-! The two Wilson actions with the flux at the same plaquettes as in the target. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
variable {N : ℕ+} {c : SU2 → ℝ}

def face (p : Bool) (s : Lattice N × Fin 4 × Fin 4) (U : GaugeField N) : SU2 :=
  if p then fluxSign s.1 s.2.1 s.2.2 * plaquette U s.1 s.2.1 s.2.2
  else plaquette U s.1 s.2.1 s.2.2

theorem face_cont (p : Bool) (s : Lattice N × Fin 4 × Fin 4) : Continuous (face p s) := by
  cases p
  · exact plaquette_continuous s.1 s.2.1 s.2.2
  · exact continuous_const.mul (plaquette_continuous s.1 s.2.1 s.2.2)

def half (g : SU2) : ℝ := (trace g.val).re / 2

theorem half_le (g : SU2) : |half g| ≤ 1 := by
  have k := entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.mp g.property).1
  rw [half, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num)]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [trace_fin_two]
  exact (norm_add_le _ _).trans ((add_le_add (k 0 0) (k 1 1)).trans (by norm_num))

def action (p : Bool) (U : GaugeField N) : ℝ :=
  ∑ s : Lattice N × Fin 4 × Fin 4, if s.2.1 < s.2.2 then half (face p s U) else 0

theorem action_cont (p : Bool) : Continuous (action (N := N) p) := by
  refine continuous_finsetSum _ fun s _ => ?_
  split_ifs
  · exact (Complex.continuous_re.comp
      (Continuous.matrix_trace (continuous_subtype_val.comp (face_cont p s)))).div_const _
  · exact continuous_const

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.face
#print axioms TargetVacuumContinuation.face_cont
#print axioms TargetVacuumContinuation.half
#print axioms TargetVacuumContinuation.half_le
#print axioms TargetVacuumContinuation.action
#print axioms TargetVacuumContinuation.action_cont
