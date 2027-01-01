import TargetOverlapRow.Reading

/-! The actual doubled plaquette gives a unit-bounded coefficient for each of three colors. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}

open Matrix

theorem trace_two (M : Matrix (Fin 2) (Fin 2) ℂ) : ‖trace M‖ ≤ 2 * ‖M‖ := by
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_entry M 0 0) (norm_entry M 1 1))

theorem pauli_norm (a : Fin 3) : ‖pauli a‖ = 1 :=
  CStarRing.norm_of_mem_unitary (by constructor <;> rw [pauli_adjoint, pauli_sq])

theorem loop_bound (p : SU2) (c : Fin 3) :
    ‖trace (pauli c * p.val) / (2 * Complex.I)‖ ≤ 1 := by
  have hp : ‖p.val‖ = 1 := CStarRing.norm_of_mem_unitary
    (mem_specialUnitaryGroup_iff.mp p.property).1
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine (trace_two _).trans ?_
  have h := norm_mul_le (pauli c) p.val
  rw [pauli_norm, hp] at h
  linarith

theorem strength_bound (U : GaugeField (N * 2)) (y : Paper.Lattice N)
    (ρ σ : Fin 4) (c : Fin 3) : ‖fieldStrength U y ρ σ c‖ ≤ 1 :=
  loop_bound (plaquette U (fineSite y) ρ σ) c

theorem strength_continuous (y : Paper.Lattice N) (ρ σ : Fin 4) (c : Fin 3) :
    Continuous (fun U : GaugeField (N * 2) => fieldStrength U y ρ σ c) := by
  have p := plaquette_continuous (fineSite y) ρ σ
  unfold fieldStrength
  fun_prop

end
end TargetOverlapRow

#print axioms TargetOverlapRow.trace_two
#print axioms TargetOverlapRow.pauli_norm
#print axioms TargetOverlapRow.loop_bound
#print axioms TargetOverlapRow.strength_bound
#print axioms TargetOverlapRow.strength_continuous
