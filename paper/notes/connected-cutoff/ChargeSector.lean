import WilsonSector

/-! # A shifted Fourier sum for every index sector

A grid longer than twice the full frequency range avoids aliasing for
every shift at once. The integral is oriented before taking real parts.
-/
set_option maxHeartbeats 750000
namespace Paper.Occupied
open MeasureTheory Complex
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

def chargeSector (μ : Measure (GaugeField (N*2))) (m : ℝ) (k : ℤ) :=
  ∫ U, if latticeIndex cut (fermionLinks U) = 2*(k:ℂ)
    then ‖gluinoIntegral cut (fermionLinks U) m 0‖ else 0 ∂μ

theorem chargeSector_zero (μ : Measure (GaugeField (N*2))) (m : ℝ) :
    chargeSector cut μ m 0 = zeroSector cut μ m := by
  simp [chargeSector,zeroSector]

def angularCoefficient (μ : Measure (GaugeField (N*2))) (m θ : ℝ) :=
  ∫ U, axialMass cut (fermionLinks U) m θ ∂μ

theorem shifted_projector (U : GaugeField N) (hu : Regular U) {m : ℝ} (hm : 0 ≤ m)
    (k : ℤ) (hk : k.natAbs ≤ 6*N.val^4) {L : ℕ} (hl : 2*(6*N.val^4) < L) :
    (∑ n ∈ Finset.range L, Complex.exp (-I * ↑(2*Real.pi*n/L:ℝ) * k) *
        axialMass cut U m (2*Real.pi*n/L)) =
      if latticeIndex cut U = 2*(k:ℂ) then (L:ℂ) * ↑‖gluinoIntegral cut U m 0‖ else 0 := by
  obtain ⟨r,hr,he⟩ := axial_frequency cut U hu
  have hh (θ : ℝ) : Complex.exp (-I * θ * k) * axialMass cut U m θ =
      Complex.exp (I * θ * (latticeIndex cut U - 2*k) / 2) * ↑‖gluinoIntegral cut U m 0‖ := by
    rw [axialMass_eq cut _ hu,massPoly_norm cut _ hu hm,← mul_assoc,← Complex.exp_add]
    congr 2
    ring
  have hi : (r-k).natAbs < L := by omega
  have hq : latticeIndex cut U - 2*(k:ℂ) = 2*↑(r-k:ℤ) := by rw [he]; push_cast; ring
  simp_rw [hh]
  rw [← Finset.sum_mul,axial_fourier (by omega) _ ⟨r-k,hi,hq⟩,ite_mul,zero_mul]
  simp only [sub_eq_zero]

variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem chargeSector_projector {m : ℝ} (hm : 0 ≤ m)
    (k : ℤ) (hk : k.natAbs ≤ 6*N.val^4) {L : ℕ} (hl : 2*(6*N.val^4) < L) :
    (∑ n ∈ Finset.range L, Complex.exp (-I * ↑(2*Real.pi*n/L:ℝ) * k) *
        angularCoefficient cut μ m (2*Real.pi*n/L)) =
      (L:ℂ) * ↑(chargeSector cut μ m k) := by
  have hi (n : ℕ) := (axialMass_integrable cut h m (2*Real.pi*n/L)).const_mul
    (Complex.exp (-I * ↑(2*Real.pi*n/L:ℝ) * k))
  unfold angularCoefficient chargeSector
  simp_rw [← integral_const_mul,← integral_complex_ofReal]
  rw [← integral_const_mul,← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_congr_ae ?_
  filter_upwards [h] with U hu
  rw [shifted_projector _ _ hu hm k hk hl]
  split <;> simp

theorem chargeSector_integrable {m : ℝ} (hm : 0 ≤ m)
    (k : ℤ) (hk : k.natAbs ≤ 6*N.val^4) :
    Integrable (fun U => if latticeIndex cut (fermionLinks U) = 2*(k:ℂ)
      then ‖gluinoIntegral cut (fermionLinks U) m 0‖ else 0) μ := by
  let L := 2*(6*N.val^4)+1
  have hl : 2*(6*N.val^4) < L := Nat.lt_succ_self _
  have hp : (L:ℝ) ≠ 0 := by positivity
  have hi (n : ℕ) := (axialMass_integrable cut h m (2*Real.pi*n/L)).const_mul
    (Complex.exp (-I * ↑(2*Real.pi*n/L:ℝ) * k))
  refine ((integrable_finsetSum (Finset.range L) (fun i _ => hi i)).re.div_const
    (L:ℝ)).congr ?_
  filter_upwards [h] with U hu
  rw [shifted_projector _ _ hu hm k hk hl]
  split <;> simp [hp]

end
end Paper.Occupied
