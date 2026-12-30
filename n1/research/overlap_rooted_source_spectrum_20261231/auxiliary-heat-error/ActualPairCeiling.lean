import ActualCompletePairFrame
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! Upper spectral limit on every actual regular linked eigenpair:
not merely the gap, but the owner's uniform operator norm ceiling. -/
set_option autoImplicit false
noncomputable section
namespace Step18Aux.Heat
open Matrix Complex
open scoped Matrix.Norms.L2Operator InnerProductSpace
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
variable {N : ℕ+} {U : Paper.GaugeField (N*2)}
variable (h : Paper.Regular (Paper.fermionLinks U))

theorem actual_lam_ceiling (j : ActualPair h) : |actualLam h j|≤13 := by
  have hx := pairVec_eig h (j,0)
  have hn : pairVec h (j,0)≠0 := by
    intro hz
    have hh := pairVec_diag h (j,0)
    rw [hz,inner_zero_left] at hh
    norm_num at hh
  have he : (actualLam h j:ℂ)∈spectrum ℂ (Matrix.toEuclideanLin (Hlinked N U)) :=
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨hx,hn⟩).mem_spectrum
  rw [Matrix.spectrum_toLpLin 2] at he
  have hh : (actualLam h j:ℂ)∈spectrum ℂ
      (reindexOp N (targetCut N) (Hlinked N U)) := by
    rw [AlgEquiv.spectrum_eq]
    exact he
  rw [linked_h_reindex] at hh
  have hb := (spectrum.norm_le_norm_of_mem hh).trans ((Paper.step02 _ _ h).2.1)
  simpa [Complex.norm_real,Real.norm_eq_abs] using hb

#print axioms actual_lam_ceiling
end Step18Aux.Heat
