import ActualU01SubordinateCollarTransfer432
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualFiniteRegulatorProduct
variable {n : ℕ} [NeZero n]

def collarRealFactor (a : Mat2 → ℝ) (z : ℝ) (p : CollarLabel n) (U : Config n) : ℝ :=
  if p.2.1 < p.2.2 then 1+z*(a (plaquette U p.1 p.2.1 p.2.2)-1) else 1

theorem collarRealFactor_nonneg (a : Mat2 → ℝ) (ha : ∀ u, a u ∈ Icc (0:ℝ) 1)
    (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) (p : CollarLabel n) (U : Config n) :
    0 ≤ collarRealFactor a z p U := by
  unfold collarRealFactor
  split
  · have h := ha (plaquette U p.1 p.2.1 p.2.2)
    have h0 : 0 ≤ 1-z := sub_nonneg.mpr hz.2
    have h1 := mul_nonneg hz.1 h.1
    linarith
  · norm_num

theorem subordinateVacuum_point (β m : ℝ) (a : Mat2 → ℝ) (g : Config n → ℝ)
    (hg : ∀ U, (g U : ℂ) = (gaugeDensity β U : ℂ) * vacuum U m) (z : ℝ) (U : Config n) :
    value (univ : Finset (CollarLabel n)) (fixedCollarWeight β)
      (collarDifference β (fun u => collar u * a u)) (actualCollarVacuum m) (z:ℂ) U =
      ((g U * ∏ p : CollarLabel n, collarRealFactor a z p U : ℝ):ℂ) := by
  rw [actualSubordinateDelta]
  unfold value actualCollarVacuum
  have hfac (p : CollarLabel n) : fixedCollarWeight β p U + (z:ℂ) * (fixedCollarWeight β p U * collarAttenuationDiff a p U) =
      fixedCollarWeight β p U * (collarRealFactor a z p U : ℂ) := by
    unfold collarRealFactor collarAttenuationDiff
    split <;> simp_all <;> ring
  simp_rw [hfac, Finset.prod_mul_distrib, fixedWeight_prod, Complex.ofReal_mul, Complex.ofReal_prod, hg]
  ring

theorem actualU01SubordinateVacuumNonzero (β m : ℝ) (a : Mat2 → ℝ) (g : Config n → ℝ)
    (hg : ∀ U, (g U : ℂ) = (gaugeDensity β U : ℂ) * vacuum U m)
    (hg0 : ∀ U, 0 ≤ g U)
    (hV : Integrable (fun U : Config n => (gaugeDensity β U : ℂ) * vacuum U m) (linkMeasure n))
    (hm : ∀ p : CollarLabel n, Measurable (collarAttenuationDiff a p))
    (ha : ∀ u, a u ∈ Icc (0:ℝ) 1)
    (G : Set (Config n)) (hG : 0 < linkMeasure n G)
    (hgood : ∀ U ∈ G, 0 < g U ∧ ∀ p : CollarLabel n, p.2.1 < p.2.2 → a (plaquette U p.1 p.2.1 p.2.2) = 1)
    (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    N (linkMeasure n) univ (fixedCollarWeight β) (collarDifference β (fun u => collar u * a u)) (actualCollarVacuum (n:=n) m) (z:ℂ) ≠ 0 := by
  let R : Config n → ℝ := fun U => g U * ∏ p : CollarLabel n, collarRealFactor a z p U
  have hEq (U : Config n) : value (univ : Finset (CollarLabel n)) (fixedCollarWeight β)
      (collarDifference β (fun u => collar u * a u)) (actualCollarVacuum m) (z:ℂ) U = (R U:ℂ) :=
    subordinateVacuum_point β m a g hg z U
  have hInt : Integrable (fun U : Config n => value (univ : Finset (CollarLabel n)) (fixedCollarWeight β)
      (collarDifference β (fun u => collar u * a u)) (actualCollarVacuum m) (z:ℂ) U) (linkMeasure n) := by
    simp_rw [expansion]
    apply integrable_finsetSum
    intro T hT
    exact (actualSubordinateCoefficientsIntegrable β a (actualCollarVacuum (n:=n) m) hV hm ha T).const_mul _
  have hIntR : Integrable R (linkMeasure n) := by
    have h := hInt.re
    change Integrable (fun U : Config n => (value (univ : Finset (CollarLabel n)) (fixedCollarWeight β)
      (collarDifference β (fun u => collar u * a u)) (actualCollarVacuum m) (z:ℂ) U).re) (linkMeasure n) at h
    simpa only [hEq, Complex.ofReal_re] using h
  have hNonneg : ∀ U, 0 ≤ R U := fun U => mul_nonneg (hg0 U)
    (Finset.prod_nonneg fun p hp => collarRealFactor_nonneg a ha z hz p U)
  have hSupport : G ⊆ Function.support R := by
    intro U hU
    obtain ⟨hpos,hf⟩ := hgood U hU
    have hp (p : CollarLabel n) : collarRealFactor a z p U = 1 := by
      unfold collarRealFactor
      split
      · rw [hf p ‹_›]; ring
      · rfl
    have hval : R U = g U := by simp [R,hp]
    exact (hval.symm ▸ hpos).ne'
  have hPos : 0 < ∫ U, R U ∂linkMeasure n :=
    (integral_pos_iff_support_of_nonneg hNonneg hIntR).2 (hG.trans_le (measure_mono hSupport))
  unfold N
  simp_rw [hEq]
  rw [integral_complex_ofReal]
  exact_mod_cast hPos.ne'

#print axioms collarRealFactor_nonneg
#print axioms subordinateVacuum_point
#print axioms actualU01SubordinateVacuumNonzero
end XuGap
