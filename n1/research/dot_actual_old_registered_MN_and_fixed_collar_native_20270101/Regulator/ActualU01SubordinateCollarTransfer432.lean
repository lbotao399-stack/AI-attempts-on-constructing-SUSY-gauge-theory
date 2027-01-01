import ActualSubordinateCollarCoeff432
open MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualFiniteRegulatorProduct
variable {n : ℕ} [NeZero n]

def collarAttenuationDiff (a : Mat2 → ℝ) (p : CollarLabel n) (U : Config n) : ℂ :=
  if p.2.1 < p.2.2 then ((a (plaquette U p.1 p.2.1 p.2.2) - 1 : ℝ) : ℂ) else 0

theorem actualSubordinateDelta (β : ℝ) (a : Mat2 → ℝ) :
    collarDifference (n:=n) β (fun u => collar u * a u) =
      fun p U => fixedCollarWeight β p U * collarAttenuationDiff a p U := by
  funext p U
  unfold collarDifference runningCollarWeight fixedCollarWeight collarAttenuationDiff plaquetteWeight
  split <;> simp_all <;> ring

theorem actualSubordinateCoefficientsIntegrable (β : ℝ) (a : Mat2 → ℝ) (F : Config n → ℂ)
    (hF : Integrable (fun U => (gaugeDensity β U : ℂ) * F U) (linkMeasure n))
    (hm : ∀ p : CollarLabel n, Measurable (collarAttenuationDiff a p))
    (ha : ∀ u, a u ∈ Icc (0:ℝ) 1) (T : Finset (CollarLabel n)) :
    Integrable (coeff univ (fixedCollarWeight β) (collarDifference β (fun u => collar u * a u)) F T) (linkMeasure n) := by
  rw [actualSubordinateDelta]
  apply subordinate_coeff_integrable (linkMeasure n) univ (fixedCollarWeight β) (collarAttenuationDiff a) F
  · have he : (fun U : Config n => F U * ∏ p : CollarLabel n, fixedCollarWeight β p U) =
        fun U => (gaugeDensity β U : ℂ) * F U := by
      funext U
      rw [fixedWeight_prod, mul_comm]
    rw [he]
    exact hF
  · intro p hp; exact hm p
  · intro p hp U
    unfold collarAttenuationDiff
    split
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h := ha (plaquette U p.1 p.2.1 p.2.2)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · simp
  · simp

theorem actualU01SubordinateCollarTransfer (β m : ℝ) (a : Mat2 → ℝ) (k : ℕ)
    (f : Config n → Fin k → Slot n → ℂ)
    (hF : Integrable (fun U => (gaugeDensity β U : ℂ) * fieldWord U m k (f U)) (linkMeasure n))
    (hV : Integrable (fun U : Config n => (gaugeDensity β U : ℂ) * vacuum U m) (linkMeasure n))
    (hm : ∀ p : CollarLabel n, Measurable (collarAttenuationDiff a p))
    (ha : ∀ u, a u ∈ Icc (0:ℝ) 1)
    (hD : ∀ z : ℝ, z ∈ Icc (0:ℝ) 1 → N (linkMeasure n) univ (fixedCollarWeight β) (collarDifference β (fun u => collar u * a u)) (actualCollarVacuum (n:=n) m) (z:ℂ) ≠ 0) :
    actualU01CollarPath β m (fun u => collar u * a u) k f 1 - expectation β m k f =
      ∫ z in (0:ℝ)..1, connected (linkMeasure n) (univ : Finset (CollarLabel n)) (fixedCollarWeight β)
        (collarDifference β (fun u => collar u * a u)) (actualCollarSource m k f) (actualCollarVacuum m) (z:ℂ) := by
  apply actualU01FixedCollarTransfer β m (fun u => collar u * a u) k f
  · intro T hT
    exact actualSubordinateCoefficientsIntegrable β a (actualCollarSource m k f) hF hm ha T
  · intro T hT
    exact actualSubordinateCoefficientsIntegrable β a (actualCollarVacuum (n:=n) m) hV hm ha T
  · exact hD

#print axioms actualSubordinateDelta
#print axioms actualSubordinateCoefficientsIntegrable
#print axioms actualU01SubordinateCollarTransfer
end XuGap
