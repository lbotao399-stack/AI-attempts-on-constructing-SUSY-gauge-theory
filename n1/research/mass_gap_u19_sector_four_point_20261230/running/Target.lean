import SectorRunning.Polarization
import SectorRunning.Enclose

/-! The two limiting values for normalized self-adjoint bilinears. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open Complex
variable {r : ℝ}

def distance (two : Bool) : ℝ := if two then 2 else 1

def target (two : Bool) : Mat := if two then (1/64 : ℂ) • (1:Mat) else (1:Mat)

theorem target_formula (two : Bool) : target two = ((distance two : ℂ) ^ 6)⁻¹ • (1:Mat) := by
  cases two <;> norm_num [target,distance,one_div]

theorem quad_on_diagonal (c : ℝ) (p q : Six) (i : Fin 4) :
    quad ((c:ℂ) • (1:Mat)) p q i =
      ↑(2*c + (if p = q then 2 * (phase i).re * c else 0)) := by
  by_cases h : p = q
  · subst q
    fin_cases i <;> simp [quad, phase,Matrix.one_apply] <;> ring
  · simp [quad, Matrix.one_apply, h, Ne.symm h]
    ring

def goal (two : Bool) (p q : Six) (i : Fin 4) : ℝ :=
  (2 + (if p = q then 2 * (phase i).re else 0)) * ((distance two)^6)⁻¹

theorem quad_target (two : Bool) (p q : Six) (i : Fin 4) :
    quad (target two) p q i = ↑(goal two p q i) := by
  rw [target_formula,← ofReal_pow,← ofReal_inv,quad_on_diagonal]
  unfold goal
  split <;> push_cast <;> ring

theorem squeeze_matrix {r u : ℕ → ℝ} {two : Bool} {sm : ℕ → Six → Six → Fin 4 → Bool → ℂ}
    {A : ℕ → Mat}
    (h : ∀ n p q i, Spectrum (r n) (distance two) (u n) (sm n p q i) (quad (A n) p q i))
    (hd : ∀ n, |u n - distance two| ≤ r n)
    (hs : ∀ p q i j, Tendsto (fun n => sm n p q i j) atTop (𝓝 (↑(goal two p q i) : ℂ))) :
    Tendsto A atTop (𝓝 (target two)) := by
  apply via_quad
  intro p q i
  rw [quad_target]
  exact Spectrum.limit (Eventually.of_forall fun n => h n p q i)
    (Eventually.of_forall hd) (hs p q i)

#print axioms SectorRunning.distance
#print axioms SectorRunning.target
#print axioms SectorRunning.target_formula
#print axioms SectorRunning.quad_on_diagonal
#print axioms SectorRunning.goal
#print axioms SectorRunning.quad_target
#print axioms SectorRunning.squeeze_matrix

end SectorRunning
end
