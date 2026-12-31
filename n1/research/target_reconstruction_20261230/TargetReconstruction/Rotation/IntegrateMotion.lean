import TargetReconstruction.Rotation.Nodes

/-! # Velocity of a coordinate rotation -/

namespace TargetReconstruction.Rotation.Integration
open Matrix Paper Complex
open scoped ComplexConjugate ContDiff Topology
noncomputable section

def move (ρ σ : Fin 4) (t : ℝ) (x : Space) : Space :=
  WithLp.toLp 2 (planar ρ σ t *ᵥ x.ofLp)

def axis (μ : Fin 4) : Space := EuclideanSpace.single μ 1

def speed (ρ σ : Fin 4) (x : Space) : Space :=
  x ρ • axis σ - x σ • axis ρ

variable {ρ σ : Fin 4}

private lemma formula (h : ρ ≠ σ) (x : Space) (t : ℝ) :
    move ρ σ t x = x + (Real.cos t - 1) • (x ρ • axis ρ + x σ • axis σ) +
      Real.sin t • speed ρ σ x := by
  have r (j) : planar ρ σ t ρ j =
      (if j = ρ then Real.cos t else 0) + (if j = σ then -Real.sin t else 0) := by
    by_cases hj : j = ρ
    · simp [planar,hj,h]
    · simp [planar,hj]
  have s (j) : planar ρ σ t σ j =
      (if j = σ then Real.cos t else 0) + (if j = ρ then Real.sin t else 0) := by
    by_cases hj : j = σ
    · simp [planar,hj,h.symm]
    · simp [planar,hj,h.symm]
  ext i
  by_cases hi : i = ρ
  · subst i
    simp [move,mulVec,dotProduct,r,add_mul,Finset.sum_add_distrib,ite_mul,
      axis,speed,h]
    ring
  by_cases hj : i = σ
  · subst i
    simp [move,mulVec,dotProduct,s,add_mul,Finset.sum_add_distrib,ite_mul,
      axis,speed,h.symm]
    ring
  simp [move,mulVec,dotProduct,planar,hi,hj,ite_mul,axis,speed]

lemma moveZero (h : ρ ≠ σ) (x : Space) : move ρ σ 0 x = x := by
  simp [formula h]

lemma moveDeriv (h : ρ ≠ σ) (x : Space) :
    HasDerivAt (fun t => move ρ σ t x) (speed ρ σ x) 0 := by
  simp only [formula h]
  simpa using! ((((Real.hasDerivAt_cos 0).sub_const 1).smul_const
    (x ρ • axis ρ + x σ • axis σ)).const_add x).add
      ((Real.hasDerivAt_sin 0).smul_const (speed ρ σ x))

end
end TargetReconstruction.Rotation.Integration

