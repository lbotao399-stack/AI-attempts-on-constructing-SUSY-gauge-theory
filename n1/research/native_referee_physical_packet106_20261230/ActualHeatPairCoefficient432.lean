import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
noncomputable section
open scoped BigOperators
namespace ActualHeatPairCoefficient432
variable {J : Type*} [Fintype J]

/-- A genuine paired eigenvalue appears twice in the native one-particle
trace. An ordered occupied pair is selected by o. Its reference occupation
is the positive eigenspace, with zero eigenvalues assigned empty. -/
def energy (lam : J→ℝ) (o : J→Bool) : ℝ :=
  ∑ j, if o j then 2*lam j else 0

def plusEnergy (lam : J→ℝ) : ℝ :=
  ∑ j, if 0 < lam j then 2*lam j else 0

def mismatch (lam : J→ℝ) (o : J→Bool) : ℝ :=
  ∑ j, if o j = decide (0 < lam j) then 0 else 2*|lam j|

theorem pairEnergy (lam : ℝ) (o : Bool) :
    (if o then 2*lam else 0) =
      (if 0 < lam then 2*lam else 0) -
      (if o = decide (0<lam) then 0 else 2*|lam|) := by
  by_cases h : 0 < lam
  · cases o <;> simp [h,abs_of_pos h]
  · have hh : lam ≤ 0 := le_of_not_gt h
    cases o <;> simp [h,abs_of_nonpos hh]

theorem allPairEnergy (lam : J→ℝ) (o : J→Bool) :
    energy lam o = plusEnergy lam - mismatch lam o := by
  unfold energy plusEnergy mismatch
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _=>pairEnergy (lam j) (o j))

/-- Literal every paired occupation coefficient of native heat state:
one scalar extraction at positive band, each mismatch contributes
exp(-2u|lambda|). No division by its vacuum coefficient. -/
theorem heatCoefficient (lam : J→ℝ) (o : J→Bool) (u : ℝ) :
    Real.exp (u*energy lam o) =
      Real.exp (u*plusEnergy lam) * Real.exp (-u*mismatch lam o) := by
  rw [allPairEnergy,← Real.exp_add]
  congr 1
  ring

theorem mismatch_nonneg (lam : J→ℝ) (o : J→Bool) :
    0 ≤ mismatch lam o := by
  unfold mismatch
  apply Finset.sum_nonneg
  intro j _
  split <;> positivity

/-- Uniform actual admission gap controls a changed pair factor. -/
theorem anyMismatchSuppressed {lam : J→ℝ} {o : J→Bool} {j : J}
    {γ u : ℝ} (hu : 0 ≤ u) (hg : γ ≤ |lam j|)
    (hm : o j ≠ decide (0<lam j)) :
    Real.exp (-u*mismatch lam o) ≤ Real.exp (-2*u*γ) := by
  have hterm : 2*|lam j| ≤ mismatch lam o := by
    unfold mismatch
    have h := Finset.single_le_sum (f:=fun k=>if o k = decide (0<lam k) then 0 else 2*|lam k|)
      (fun k _=>by split <;> positivity) (Finset.mem_univ j)
    simpa [hm] using h
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hterm hu, mul_le_mul_of_nonneg_left hg hu]

/-- Actual trace-zero Wilson matrix, where eigenvalues occur in pairs:
positive-band scalar is one half the full absolute trace. -/
theorem plusEnergy_traceZero (lam : J→ℝ) (h : ∑ j, 2*lam j = 0) :
    plusEnergy lam = (∑ j, 2*|lam j|)/2 := by
  have e : ∀ j, (if 0<lam j then 2*lam j else 0) =
      (2*lam j+2*|lam j|)/2 := by
    intro j
    by_cases hpos : 0<lam j
    · simp [hpos,abs_of_pos hpos]
    · simp [hpos,abs_of_nonpos (le_of_not_gt hpos)]
  unfold plusEnergy
  simp_rw [e]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,Finset.sum_add_distrib,h,zero_add]

#print axioms ActualHeatPairCoefficient432.pairEnergy
#print axioms ActualHeatPairCoefficient432.allPairEnergy
#print axioms ActualHeatPairCoefficient432.heatCoefficient
#print axioms ActualHeatPairCoefficient432.mismatch_nonneg
#print axioms ActualHeatPairCoefficient432.anyMismatchSuppressed
#print axioms ActualHeatPairCoefficient432.plusEnergy_traceZero
end ActualHeatPairCoefficient432
