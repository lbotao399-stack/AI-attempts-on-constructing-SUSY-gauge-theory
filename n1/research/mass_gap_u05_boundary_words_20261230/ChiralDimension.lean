import BoundaryWords.Chiral
import BoundaryWords.ProfileGrowth

/-! The chiral pair has engineering dimension three. Every fixed raw field has a polynomial majorant at a reference mass. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {i N b l c j : ℕ} {M : ℕ → ℝ}
open LatticeGap.Xi
variable {P : Raw}

theorem gluino_dim (α β : Fin 4) (y : Fin 3) :
    gluino α y * gluino β y ∈ rawDim 6 := by
  refine Submodule.subset_span ⟨[(Letter.gluino [] α,y),(Letter.gluino [] β,y)],
    by simp,by simp [wordWeight,Letter.weight],?_⟩
  simp [LatticeGap.word,gluino]

theorem plus_dim : plusRaw ∈ rawDim 6 := by
  rw [plus_expr]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ =>
    Submodule.sub_mem _ (gluino_dim _ _ y) (gluino_dim _ _ y))

theorem fixed_growth (q : Reference tr i M) (r : ℕ) (P : Raw) :
    Grows tr (fun N => rawCap (tr.a N) (M N) r P) :=
  growth_sum (allowed r) (fun l N => ‖coeff l P‖ * wordCap (tr.a N) (M N) l)
    fun l _ => (growth_const tr _).mul (word_growth q l)

#print axioms BoundaryWords.gluino_dim
#print axioms BoundaryWords.plus_dim
#print axioms BoundaryWords.fixed_growth

end BoundaryWords
end
