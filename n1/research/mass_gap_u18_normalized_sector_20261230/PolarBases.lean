import PhysicalSector.PolarImage

/-! Recover the six symmetric curvature entries and four spinor entries
from the original axis and spin components. -/
noncomputable section
open LatticeGap LatticeDag.RingSplit.FreeModel Complex
namespace PhysicalSector

def axisPair (i j : Fin 4) : Spin × Spin := (leftFlux μ i j, rightFlux μb i j)

theorem axis_mem (i j : Fin 4) : axisPair i j ∈ polarImage true 4 := by
  have h := polar_letter (.curv [] i j)
  simpa [axisPair, factorPair, gaugePair, weylPair, momentumWord, bosonic, Letter.weight] using h

theorem base_spin (i : Fin 2) :
    (μ i, (0:Spin)) ∈ polarImage false 3 ∧ ((0:Spin), μb i) ∈ polarImage false 3 := by
  have h (α : Fin 4) : (leftSpin μ α, rightSpin μb α) ∈ polarImage false 3 := by
    simpa [factorPair, gaugePair, weylPair, momentumWord, bosonic, Letter.weight] using
      polar_letter (.gluino [] α)
  fin_cases i
  · exact ⟨h 0, h 2⟩
  exact ⟨h 1, h 3⟩

set_option maxHeartbeats 1600000 in
theorem base_curvature_left (i j : Fin 2) :
    (μ i * μ j, (0:Spin)) ∈ polarImage true 4 := by
  have off : (μ 0 * μ 1, (0:Spin)) = (I / 4 : ℂ) • (axisPair 0 1 - axisPair 2 3) := by
    apply Prod.ext <;> apply MvPolynomial.funext <;> intro x <;>
      change spinAt x _ = spinAt x _ <;>
      simp [axisPair, spin_leftFlux, spin_rightFlux] <;>
      simp [leftFlux, rightFlux, exteriorPair, momentum] <;>
      ring_nf
    simp [I_sq]
  have diag (k : Fin 2) :
      (μ k * μ k, (0:Spin)) = (1 / 4 : ℂ) • (axisPair 0 2 + axisPair 1 3) +
        (if k = 0 then I / 4 else -I / 4) • (axisPair 0 3 - axisPair 1 2) := by
    fin_cases k <;> apply Prod.ext <;> apply MvPolynomial.funext <;> intro x <;>
      change spinAt x _ = spinAt x _ <;>
      simp [axisPair, spin_leftFlux, spin_rightFlux] <;>
      simp [leftFlux, rightFlux, exteriorPair, momentum] <;>
      ring_nf <;> simp [I_sq] <;> ring
  by_cases h : i = j
  · rw [h, diag]
    exact add_mem (Submodule.smul_mem _ _ (add_mem (axis_mem _ _) (axis_mem _ _)))
      (Submodule.smul_mem _ _ (sub_mem (axis_mem _ _) (axis_mem _ _)))
  have e : μ i * μ j = μ 0 * μ 1 := by fin_cases i <;> fin_cases j <;> simp_all [mul_comm]
  rw [e, off]
  exact Submodule.smul_mem _ _ (sub_mem (axis_mem _ _) (axis_mem _ _))

set_option maxHeartbeats 1600000 in
theorem base_curvature_right (i j : Fin 2) :
    ((0:Spin), μb i * μb j) ∈ polarImage true 4 := by
  have off : ((0:Spin), μb 0 * μb 1) = (I / 4 : ℂ) • (axisPair 0 1 + axisPair 2 3) := by
    apply Prod.ext <;> apply MvPolynomial.funext <;> intro x <;>
      change spinAt x _ = spinAt x _ <;>
      simp [axisPair, spin_leftFlux, spin_rightFlux] <;>
      simp [leftFlux, rightFlux, exteriorPair, momentum] <;>
      ring_nf
    simp [I_sq]
  have diag (k : Fin 2) :
      ((0:Spin), μb k * μb k) = (1 / 4 : ℂ) • (axisPair 0 2 - axisPair 1 3) +
        (if k = 0 then -I / 4 else I / 4) • (axisPair 0 3 + axisPair 1 2) := by
    fin_cases k <;> apply Prod.ext <;> apply MvPolynomial.funext <;> intro x <;>
      change spinAt x _ = spinAt x _ <;>
      simp [axisPair, spin_leftFlux, spin_rightFlux] <;>
      simp [leftFlux, rightFlux, exteriorPair, momentum] <;>
      ring_nf <;> simp [I_sq] <;> ring
  by_cases h : i = j
  · rw [h, diag]
    exact add_mem (Submodule.smul_mem _ _ (sub_mem (axis_mem _ _) (axis_mem _ _)))
      (Submodule.smul_mem _ _ (add_mem (axis_mem _ _) (axis_mem _ _)))
  have e : μb i * μb j = μb 0 * μb 1 := by fin_cases i <;> fin_cases j <;> simp_all [mul_comm]
  rw [e, off]
  exact Submodule.smul_mem _ _ (add_mem (axis_mem _ _) (axis_mem _ _))

#print axioms PhysicalSector.axisPair
#print axioms PhysicalSector.axis_mem
#print axioms PhysicalSector.base_spin
#print axioms PhysicalSector.base_curvature_left
#print axioms PhysicalSector.base_curvature_right
end PhysicalSector
