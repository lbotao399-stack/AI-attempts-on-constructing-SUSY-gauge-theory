import D4Bridge.UniformEnergy
import D4Bridge.PeriodWeights

/-! Average clipped absolute matrix entries over a countable set of probes. These bounded scalar observables need no operator field measurability. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

def probeMean (x : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (periodWeight i) * x i

theorem probeMean_zero (x : ℕ → ℝ≥0∞) :
    probeMean x = 0 ↔ ∀ i, x i = 0 := by
  constructor
  · intro h i
    have h₀ : ENNReal.ofReal (periodWeight i) * x i ≤ probeMean x :=
      ENNReal.le_tsum (f := fun k => ENNReal.ofReal (periodWeight k) * x k) i
    rw [h] at h₀
    exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp h₀)).resolve_left
      (ENNReal.ofReal_pos.mpr (periodWeight_pos i)).ne'
  · intro h
    simp [probeMean,h]

theorem probeMean_le (x : ℕ → ℝ≥0∞) (h : ∀ i, x i ≤ 1) : probeMean x ≤ 1 := by
  refine le_trans (b := ∑' i, ENNReal.ofReal (periodWeight i)) ?_ periodWeight_mass.le
  exact ENNReal.tsum_le_tsum (fun i => mul_le_of_le_one_right (zero_le _) (h i))

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : Ξ → JointSpectrum H) (u : Ξ → ℕ → H) (hd : ∀ᵐ t ∂ν, DenseRange (u t))
    (hm : ∀ n i j : ℕ, Measurable fun t =>
      ⟪u t i,(J t).HP ((n:ℝ)+1)⁻¹ (u t j)⟫_ℂ)

def probeMass (n : ℕ) (t : Ξ) : ℝ≥0∞ :=
  probeMean fun i => probeMean fun j =>
    min 1 (ENNReal.ofReal ‖⟪u t i,(J t).HP ((n:ℝ)+1)⁻¹ (u t j)⟫_ℂ‖)

omit [MeasurableSpace Ξ] in
theorem probeMass_le (n : ℕ) (t : Ξ) : probeMass J u n t ≤ 1 :=
  probeMean_le _ (fun _ => probeMean_le _ (fun _ => min_le_left _ _))

include hm in
theorem probeMass_measurable (n : ℕ) : Measurable (probeMass J u n) :=
  Measurable.ennreal_tsum fun i => measurable_const.mul
    (Measurable.ennreal_tsum fun j => measurable_const.mul
      (measurable_const.min (hm n i j).norm.ennreal_ofReal))

omit [MeasurableSpace Ξ] in
theorem probeMass_zero (n : ℕ) (t : Ξ) :
    probeMass J u n t = 0 ↔ ∀ i j, ⟪u t i,(J t).HP ((n:ℝ)+1)⁻¹ (u t j)⟫_ℂ = 0 := by
  simp only [probeMass,probeMean_zero]
  have aux (z : ℂ) : min 1 (ENNReal.ofReal ‖z‖) = 0 ↔ z = 0 := by
    rw [← nonpos_iff_eq_zero,min_le_iff]
    simp
  simp only [aux]

#print axioms XuGap.NativeSchwartz.probeMean
#print axioms XuGap.NativeSchwartz.probeMean_zero
#print axioms XuGap.NativeSchwartz.probeMean_le
#print axioms XuGap.NativeSchwartz.probeMass
#print axioms XuGap.NativeSchwartz.probeMass_le
#print axioms XuGap.NativeSchwartz.probeMass_measurable
#print axioms XuGap.NativeSchwartz.probeMass_zero
end XuGap.NativeSchwartz
