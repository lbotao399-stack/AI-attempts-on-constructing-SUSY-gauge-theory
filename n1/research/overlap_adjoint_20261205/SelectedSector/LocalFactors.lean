import SelectedSector.CenteredLetter
import XuGap.ActualU1FiniteWellDefined

/-! Ordered Wilson differences with the original AP spin seams.
The adjoint color differences of the clover are periodic. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
open PositiveHistory
variable {r : FixedRegulator} {s : ActualU1ResidualStage}
open ActualMicroscopicRowsU01 ActualU1GaugeContinuityU01
variable {n : ℕ} [NeZero n]

def spinDiffs (U : Config n) : List (Fin 4) → Op n
  | [] => 1
  | μ :: ds => wilsonDiff U μ * spinDiffs U ds

theorem spinDiffs_continuous (ds : List (Fin 4)) :
    Continuous (fun U : Config n => spinDiffs U ds) := by
  induction ds with
  | nil => exact continuous_const
  | cons μ ds ih =>
    exact (continuous_const.smul
      ((shift_continuous μ).sub (shift_continuous μ).matrix_conjTranspose)).mul ih

def colorDiff (U : Config n) (μ : Fin 4)
    (v : ActualFiniteSU2OverlapU01.Site n → Fin 3 → ℂ) (x : ActualFiniteSU2OverlapU01.Site n)
    (i : Fin 3) : ℂ :=
  1/2 * ((∑ j, (adjColor (U (x,μ)) i j : ℂ) * v (advance x μ) j) -
    ∑ j, (adjColor (U (retreat x μ,μ)) j i : ℂ) * v (retreat x μ) j)

def cloverJet (U : Config n) (ρ σ : Fin 4) :
    List (Fin 4) → ActualFiniteSU2OverlapU01.Site n → Fin 3 → ℂ
  | [] => fun x i => (curvatureCoord U x ρ σ i : ℂ)
  | μ :: ds => colorDiff U μ (cloverJet U ρ σ ds)

theorem cloverJet_continuous (ρ σ : Fin 4) (ds : List (Fin 4)) :
    ∀ x i, Continuous (fun U : Config n => cloverJet U ρ σ ds x i) := by
  induction ds with
  | nil =>
    intro x i
    exact Complex.continuous_ofReal.comp (continuous_const.mul
      (traceReal_continuous.comp (continuous_const.mul (actual_clover_continuous x ρ σ))))
  | cons μ ds ih =>
    intro x i
    simp only [cloverJet,colorDiff]
    apply continuous_const.mul
    apply Continuous.sub
    · exact continuous_finset_sum _ fun j _ => (Complex.continuous_ofReal.comp
        ((adjColor_continuous i j).comp (continuous_apply (x,μ)))).mul (ih _ _)
    · exact continuous_finset_sum _ fun j _ => (Complex.continuous_ofReal.comp
        ((adjColor_continuous j i).comp (continuous_apply (retreat x μ,μ)))).mul (ih _ _)

#print axioms XuGap.SelectedSector.spinDiffs
#print axioms XuGap.SelectedSector.spinDiffs_continuous
#print axioms XuGap.SelectedSector.colorDiff
#print axioms XuGap.SelectedSector.cloverJet
#print axioms XuGap.SelectedSector.cloverJet_continuous
end XuGap.SelectedSector
