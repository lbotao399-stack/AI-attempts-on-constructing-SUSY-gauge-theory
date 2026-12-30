import ThermalWords.EveryPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! Smooth dependence of every source minor on the Dirac matrix, even where its Pfaffian vanishes. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap LatticeDag.Ordered LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ}

theorem entry_smooth (i j : Fin (slotCount n)) :
    ContDiff ℂ 1 (fun S : Op n => orderedMatrix (charge*S) i j) := by
  let L : Op n →ₗ[ℂ] ℂ := {
    toFun S := orderedMatrix (charge*S) i j
    map_add' S T := by rw [mul_add]; rfl
    map_smul' a S := by rw [mul_smul_comm]; rfl }
  exact L.toContinuousLinearMap.contDiff

theorem minor_smooth (k : ℕ) (f : Fin k → Fin (slotCount n) → ℂ) :
    ContDiff ℂ 1 (fun S : Op n => orderedWord (slotCount n) k (orderedMatrix (charge*S)) f) := by
  unfold orderedWord
  split
  · exact contDiff_const
  · split
    · apply ContDiff.div_const
      apply ContDiff.sum
      intro π _
      apply ContDiff.mul contDiff_const
      exact contDiff_prod fun j _ => entry_smooth _ _
    · exact contDiff_const

theorem berezin_smooth (w : Obs n) : ContDiff ℂ 1 fun S : Op n => berezinOf (charge*S) w := by
  simp only [berezinOf, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum]
  exact ContDiff.sum fun l _ => contDiff_const.smul (minor_smooth _ _)

#print axioms ThermalWords.entry_smooth
#print axioms ThermalWords.minor_smooth
#print axioms ThermalWords.berezin_smooth

end ThermalWords
end
