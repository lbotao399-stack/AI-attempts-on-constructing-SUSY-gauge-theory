import GroupedPaths.TableLimit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import OriginalActualWickLetterWeight851

/-! The signed assignment series sums unconditionally to the actual ordered exterior coefficient. Summation over the full exterior basis takes place before the bound. The last estimate uses the original letter weight. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualGeneratedPathRow851 ActualRecordPathAssignments851 ActualWickGeneratedBase851
open ActualSignedWickAssignmentRead851 ActualExteriorCoefficientRead851 ActualCanonicalOpenWord851
open ActualWickOrderedRecords851 ActualOrderedPathProduct851 MagneticGrid
variable {n : ℕ} {O : Fin n → Type} {P : (i : Fin n) → Fin n → Type}
    {Out : Type} [LinearOrder Out]
open ActualWickTablePolynomial851 ActualWickLetterWeight851 Filter Topology
variable [Fintype Out]
variable (a : ∀ i, O i → ℂ) (c : ∀ i j, P i j → ℂ) (target : ∀ i, O i → Out)
    (h : ℝ)
variable {wo : ∀ i, O i → ℝ} {wp : ∀ i j, P i j → ℝ} {s b r : ℝ}
    (ho : ∀ i p, ‖a i p‖ ≤ wo i p) (hp : ∀ i j p, ‖c i j p‖ ≤ wp i j p)
    (rows : Rows wo wp s b) (hr : 0 < r) (budget : s + b / (r*h^2) ≤ r)

include ho hp rows hr budget in
theorem complete_hasSum (out : Finset Out) :
    HasSum (generatedActualPayload a c target h out) (completeRead a c target h out) := by
  classical
  have sm := summable_payload a c target h ho hp rows hr budget out
  have t : Tendsto (fun u => ∑ d ∈ u, generatedActualPayload a c target h out d)
      atTop (𝓝 (∑' d, generatedActualPayload a c target h out d)) := sm.hasSum
  have hsub := t.comp (roster_exhausts (O := O) (P := P))
  have lim := finite_read_limit a c target h ho hp rows out
  have e := tendsto_nhds_unique hsub lim
  exact e ▸ sm.hasSum

include ho hp rows hr budget in
theorem complete_norm :
    (∑ out : Finset Out, ‖completeRead a c target h out‖) ≤ r^n := by
  have sm (out : Finset Out) := summable_payload a c target h ho hp rows hr budget out
  have bnd := (total_mass a c target h ho hp rows hr budget).2
  rw [Summable.tsum_finsetSum (f := fun out d => ‖generatedActualPayload a c target h out d‖)
    (fun out _ => (sm out).norm)] at bnd
  apply le_trans _ bnd
  apply Finset.sum_le_sum
  intro out _
  rw [← (complete_hasSum a c target h ho hp rows hr budget out).tsum_eq]
  exact norm_tsum_le_tsum_norm (sm out).norm

def unscaledRead (out : Finset Out) : ℂ :=
  actualTableRead (fun _ => (Finset.univ : Finset Out).toList)
    (fun i y => ∑' p, toOutput a target i y p)
    (fun i j => ∑' p, c i j p) (List.finRange n) out

theorem letter_norm (hh : 0 < h) (out : Finset Out) :
    h^out.card * ‖unscaledRead a c target out‖ = h^n * ‖completeRead a c target h out‖ := by
  have e := actualTableLetterWeight (fun _ => (Finset.univ : Finset Out).toList)
    (fun i y => ∑' p, toOutput a target i y p)
    (fun i j => ∑' p, c i j p) (List.finRange n) out (h : ℂ)
    (Complex.ofReal_ne_zero.mpr hh.ne')
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
    List.length_finRange, unscaledRead, completeRead] using congrArg norm e.symm

include ho hp rows hr budget in
theorem weighted_norm (hh : 0 < h) :
    (∑ out : Finset Out, h^out.card * ‖unscaledRead a c target out‖) ≤ (h*r)^n := by
  simp_rw [letter_norm a c target h hh]
  rw [← Finset.mul_sum, mul_pow]
  exact mul_le_mul_of_nonneg_left (complete_norm a c target h ho hp rows hr budget) (by positivity)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.complete_hasSum
#print axioms XuGap.GroupedPaths.complete_norm
#print axioms XuGap.GroupedPaths.unscaledRead
#print axioms XuGap.GroupedPaths.letter_norm
#print axioms XuGap.GroupedPaths.weighted_norm
