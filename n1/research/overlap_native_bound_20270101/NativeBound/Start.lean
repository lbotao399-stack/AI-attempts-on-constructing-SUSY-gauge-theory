import NativeBound.Sweep
import NativeFlow.History
import NativeFlow.Placement

/-! Identify the unsolved matrix and projected seed in the actual starting history. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable (H : History tr w d r q t N)

def startMatrix (A : Start d) : Module.End ℂ (Inputs LevelFlow.Field true d) :=
  ReadingFit.matrix A.level.tests.read A.level.columns true d

def rawRead (A : Start d) : Label →ₗ[ℂ] Inputs LevelFlow.Field true d :=
  (readings A.level.tests.read true d).comp (A.seed d)

theorem start_cost {M : ℝ} (m : 0 ≤ M)
    (a : ∀ x, ‖startMatrix H.initial x‖ ≤ M * ‖x‖) (v : Label) :
    ‖H.fit v‖ ≤ (2+M)^(d+1) * ‖rawRead H.initial v‖ := by
  have h := solve_bound m a (ReadingFit.rank (b := true) (d := d)) (fun j => (valid j).2)
    (rawRead H.initial v)
  have z : 0 ≤ (2+M)^(d+1) * ‖rawRead H.initial v‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg z).mpr
  intro i
  exact (norm_le_pi_norm _ (input i)).trans h

theorem placed_cost {M : ℝ} (m : 0 ≤ M)
    (a : ∀ x, ‖startMatrix H.initial x‖ ≤ M * ‖x‖) (v : Label) :
    ‖H.weighted.fit v‖ ≤ ‖initialFactor tr q t d‖ *
      ((2+M)^(d+1) * ‖rawRead H.initial v‖) := by
  rw [H.factor_fit,norm_smul]
  exact mul_le_mul_of_nonneg_left (start_cost H m a v) (norm_nonneg _)

end NativeBound

#print axioms NativeBound.start_cost
#print axioms NativeBound.placed_cost
