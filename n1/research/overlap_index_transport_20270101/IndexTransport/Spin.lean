import IndexTransport.Holonomy

/-! Literal boundary conditions for arbitrary subsets of the four axes. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
namespace IndexTransport

variable {n : ℕ} [NeZero n]

/-- The true directions retain antiperiodic sign across their positive seam. -/
def shiftWith (U : Config n) (s : Fin 4 → Bool) (μ : Fin 4) : Op n :=
  fun i j => if j.1 = advance i.1 μ ∧ i.2.1 = j.2.1 then
    (if s μ ∧ (coord i.1 μ).val + 1 = n then (-1:ℂ) else 1) *
      (adjColor (U (i.1,μ)) i.2.2 j.2.2 : ℂ) else 0

def mask (s : Fin 4 → Bool) (μ : Fin 4) : ℂ := if s μ then 1 else -1

theorem signs (s : Fin 4 → Bool) : Circular (mask s) := by
  intro μ
  unfold mask
  split <;> simp

theorem literal (U : Config n) (s : Fin 4 → Bool) :
    changed U (mask s) = shiftWith U s := by
  funext μ
  ext i j
  rw [changed,boundary,Matrix.diagonal_mul]
  by_cases e : s μ = true <;> by_cases b : (coord i.1 μ).val + 1 = n <;>
    simp [edge,mask,shift,shiftWith,spinSeam,e,b]

def polynomial (T : Fin 4 → Op n) : Op n :=
  chir * (-1 + ∑ μ : Fin 4, (1 - (1/2:ℂ) • (T μ + star (T μ)) +
    liftSpin (gammaSpin μ) * ((1/2:ℂ) • (T μ - star (T μ)))))

def kernel (U : Config n) (s : Fin 4 → Bool) := polynomial (shiftWith U s)

theorem rotated (U : Config n) (s : Fin 4 → Bool) :
    (rotate U (signs s)).H = kernel U s := by
  rw [kernel, ← literal U s]
  rfl

def thermal (t : Fin 4) (μ : Fin 4) : Bool := decide (μ = t)

theorem thermal_values (t μ : Fin 4) : thermal t μ = true ↔ μ = t := by
  simp [thermal]

theorem four (U : Config n) : kernel U (fun _ => true) = wilsonH U := by
  have e : shiftWith U (fun _ => true) = shift U := by
    funext μ
    ext i j
    simp [shiftWith,shift,spinSeam]
  rw [kernel,e]
  rfl

end IndexTransport

#print axioms IndexTransport.signs
#print axioms IndexTransport.literal
#print axioms IndexTransport.rotated
#print axioms IndexTransport.thermal_values
#print axioms IndexTransport.four
