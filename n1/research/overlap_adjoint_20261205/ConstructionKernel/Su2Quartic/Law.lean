import Su2Quartic.Read

/-! Real nonnegative conditional weight on the original Haar fiber. The support is exactly the nonzero gauge action. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


open ActualU1GaugeContinuityU01 ActualU2GaugeMass
variable [NeZero n] {β m : ℝ} {U : Config (n*3)}

/-- Gauge action, Gaussian divisor and the lifted Pfaffian on the original
spin structure. There is no pointwise division by a fermion integral. -/
def density (β m : ℝ) (U : Config (n*3)) : ℝ :=
  gaugeDensity β U * ((3:ℝ)⁻¹^(6*n^4) * (Scalar.pf (Fine.lifted U m)).re)

theorem density_real (e : Even n) (hm : 0 ≤ m) (β : ℝ) (U : Config (n*3)) :
    (density β m U:ℂ) = (gaugeDensity β U:ℂ) * vacuumFactor U m := by
  by_cases hg : gaugeDensity β U = 0
  · simp [density,hg]
  have h : U ∈ closure {V | gaugeDensity β V ≠ 0} := subset_closure hg
  rw [density,vacuumFactor,reassemble e h hm,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_ofNat,(Scalar.positive e h hm).2.1]

theorem density_pos (e : Even n) (hm : 0 ≤ m) :
    0 < density β m U ↔ gaugeDensity β U ≠ 0 := by
  constructor
  · intro hx he
    simp [density,he] at hx
  intro h
  have hp := (Scalar.positive e (subset_closure
    (show U ∈ {V | gaugeDensity β V ≠ 0} from h)) hm).1
  exact mul_pos (lt_of_le_of_ne (gauge_density_nonnegative _ _) (Ne.symm h))
    (mul_pos (by positivity) hp)

theorem density_nonneg (e : Even n) (hm : 0 ≤ m) (β : ℝ) (U : Config (n*3)) :
    0 ≤ density β m U := by
  by_cases h : gaugeDensity β U = 0
  · simp [density,h]
  exact ((density_pos e hm).mpr h).le

theorem density_continuous (n : ℕ) [NeZero n] (β m : ℝ) :
    Continuous (density (n:=n) β m) := by
  obtain ⟨A,ha,h⟩ := overlap_representative (n:=n*3) β
  let D := fun U => (m:ℂ) • (1:Op (n*3)) + ((1-m:ℝ):ℂ) • A U + (average U)ᴴ * average U
  have hd : Continuous D := (continuous_const.add
    (continuous_const.smul ha)).add ((average_continuous n).matrix_conjTranspose.matrix_mul (average_continuous n))
  have he : density (n:=n) β m = fun U =>
      gaugeDensity β U * ((3:ℝ)⁻¹^(6*n^4) * (Scalar.pf (D U)).re) := by
    funext U
    by_cases hg : gaugeDensity β U = 0
    · simp [density,hg]
    simp only [D,h U hg,density,Fine.lifted,massive]
  rw [he]
  exact (gaugeDensity_continuous _).mul
    (continuous_const.mul (Complex.continuous_re.comp ((pf_continuous _).comp hd)))

end XuGap.Su2Construction.Quartic
end
