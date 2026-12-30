import SelectedSector.FaceTurn
import SelectedSector.ExitSigns

/-! Vacuum energy (6)–(7). The finite channel space may vary with
the number of layers. Keep the same integrand for both contractions. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap ActualFiniteSU2OverlapU01
variable {ι γ : Type} [Fintype ι] [Fintype γ] {Y : Type} [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {h : γ → Y → ℂ} {A : Y → ι → SU2}

def boundaryRotation (j : Fin 4) (exit : ι → Bool) (i : ι) : SU2 :=
  if exit i then Magnetic.omega j else 1

def entrySum (μ : Measure Y) (β : ℝ) (A : Y → ι → SU2) (h : γ → Y → ℂ) : ℂ :=
  ∑ a, facePairing μ (h a) A A (cutWeight β)

def exitSum (μ : Measure Y) (β : ℝ) (A : Y → ι → SU2) (h : γ → Y → ℂ)
    (j : Fin 4) (exit : ι → Bool) (cs : γ → List (Fin 3)) : ℂ :=
  ∑ a, exitPhase j (cs a) *
    facePairing μ (h a) A (turn (boundaryRotation j exit) A) (cutWeight β)

theorem exit_sum {β : ℝ} (b : 0 ≤ β) (hi : ∀ a, Integrable (h a) μ)
    (ha : Measurable A) (j : Fin 4) (exit : ι → Bool) (cs : γ → List (Fin 3)) :
    ‖exitSum μ β A h j exit cs‖ ≤ (entrySum μ β A h).re := by
  unfold entrySum exitSum
  rw [Complex.re_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul,exit_norm,one_mul]
  exact face_turn b (hi a) ha _

#print axioms XuGap.SelectedSector.boundaryRotation
#print axioms XuGap.SelectedSector.entrySum
#print axioms XuGap.SelectedSector.exitSum
#print axioms XuGap.SelectedSector.exit_sum
end XuGap.SelectedSector
