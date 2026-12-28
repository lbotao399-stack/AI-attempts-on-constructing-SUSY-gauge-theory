import XuGap.LocalAxialWard
import XuGap.MicroscopicSinglets

/-!
# Finite-law theorem on the original U01 input

The only parameter is the regulator itself. In particular no nonzero
partition function, selection rule, rank assumption, field estimate
or continuum witness is supplied to the theorem.
-/

noncomputable section
open Matrix MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

structure OriginalU02Law (r : ActualU1FiniteRegulator) : Prop where
  positivity : 0 < (actualU1VacuumDenominator r).re ∧ (actualU1VacuumDenominator r).im = 0
  orientation : ∀ U, originalActive r U →
    ((vacuum U masslessTuning).re : ℂ) = vacuum U masslessTuning ∧
    0 ≤ (vacuum U masslessTuning).re ∧ vacuum U masslessTuning ^ 2 = (r.actualD U).det
  probability : IsProbabilityMeasure (actualU1Law r)
  density : ∀ U, 0 ≤ actualU1Density r U
  empty : actualU1SourceFunctional r (actualU1EmptyRequest r) = 1
  vacuumRank : ∀ᵐ U ∂actualU1Law r, U ∈ originalSector r 0
  invariant : ∀ (G : Site r.geometry.n → SU2) (f : r.gaugeConfig → ℂ),
    (∫ U, f (originalChange G U) ∂actualU1Law r) = ∫ U, f U ∂actualU1Law r
  source : ∀ q : ActualU1FiniteSourceRequest r,
    actualU1SourceFunctional r q =
      rowMean r.beta (fun _ => 1) (fun U => tupleRows (q.rows (tupleConfig r.geometry.n U)))
  change : ∀ {k : ℕ} (G : Site r.geometry.n → SU2) U (B : Matrix (Fin k) r.slots ℂ),
    originalProduct r (originalChange G U) (B * (originalRotation G)ᵀ) = originalProduct r U B
  saturation : ∀ {k : ℕ} U (B : Matrix (Fin k) r.slots ℂ), originalProduct r U B ≠ 0 ↔
    originalActive r U ∧ fitsDegree r.geometry.n k ∧
      Function.Surjective B.mulVec ∧ regularOnRows (actualU1Form r U) B
  firstDegree : ∀ U, originalActive r U → ∃ s : Fin (actualU1Nullity r U) → r.slots,
    Function.Injective s ∧ originalProduct r U
      (Matrix.of fun j => r.physicalFieldRow (Pi.single (s j) 1)) ≠ 0
  threshold : ∀ {k : ℕ} U (B : Matrix (Fin k) r.slots ℂ),
    k < actualU1Nullity r U → originalProduct r U B = 0
  strata : ∀ k, MeasurableSet (originalSector r k)
  index : ∀ U, originalActive r U →
    (originalAxial r U).trace = (originalIndex r U : ℂ) ∧ Even (originalIndex r U) ∧
      |originalIndex r U| ≤ (actualU1Nullity r U : ℤ)
  barriers : ∀ t, ∀ᵐ U ∂linkMeasure r.geometry.n, offBarriers r t U
  flags : ∀ (F : FlagRule r.gaugeConfig) (q : ActualU1FiniteSourceRequest r) (j : ℕ),
    (∀ i : Fin q.degree, onOriginal r (fun U => q.rows U i)) →
      actualU1SourceFunctional r q =
        ∑ k ∈ Finset.range (q.degree+1), ∑ b : Fin j → Bool, originalFlagRead r F q k b
  contacts : ∀ {k : ℕ} U (B : Matrix (Fin k) r.slots ℂ) (u f : r.slots → ℂ),
    originalProduct r U (appendedRows B u (r.physicalEquationRow U f)) =
      originalProduct r U B * (u ⬝ᵥ equationVector r.spacing f) -
      ∑ i, (B *ᵥ equationVector r.spacing f) i * originalProduct r U (B.updateRow i u)
  separated : ∀ {k : ℕ} (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ)
    (u f : r.gaugeConfig → r.slots → ℂ),
    (∀ U, separatedSlots (u U) (f U)) → (∀ U i, separatedSlots (B U i) (f U)) →
    r.originalExpectation (k+2)
      (fun U => appendedRows (B U) (u U) (r.physicalEquationRow U (f U))) = 0
  units : ∀ g f : r.slots → ℂ,
    r.originalExpectation 2 (fun U => ![r.physicalFieldRow g,r.physicalEquationRow U f]) =
      (r.spacing^4 : ℝ) * (g ⬝ᵥ (charge *ᵥ f))
  axial : ∀ U, originalActive r U → ∀ t : ℂ,
    (NormedSpace.exp ℂ (t • originalAxial r U)).det⁻¹ = Complex.exp (-(t * originalIndex r U))
  invertibleContact : ∀ (M : Submodule ℂ (r.gaugeConfig → ℂ)) (d : ℕ),
    (∀ k ≤ d, ∀ B : Matrix (Fin k) r.slots ℂ, (fun U => originalProduct r U B) ∈ M) ↔
    (∀ k ≤ d, ∀ B : Matrix (Fin k) r.slots ℂ, (fun U => originalCorrected r U B) ∈ M)
  localWard : ∀ {k : ℕ} U (B : Matrix (Fin k) r.slots ℂ) (f : Site r.geometry.n → ℂ),
    (∑ i, axialContact r U B f i) + axialMarked r U B f =
      (∑ x, f x * axialDensity r U x) * originalCorrected r U B
  localSupport : ∀ {k : ℕ} U (B : Matrix (Fin k) r.slots ℂ)
    (f : Site r.geometry.n → ℂ) (i : Fin k),
    (∀ a, B i a ≠ 0 → f a.1 = 0) → axialContact r U B f i = 0

theorem actualU1_original_finite_law (r : ActualU1FiniteRegulator) : OriginalU02Law r where
  positivity := actualU1_partition_pos r
  orientation := by
    intro U h
    obtain ⟨h1,h2,h3,_⟩ := supported_vacuum r.geometry.even U (β := r.beta) h
      (m := masslessTuning) ⟨le_rfl,zero_le_one⟩
    exact ⟨h1,h2,h3⟩
  probability := actualU1Law_probability r
  density := actualU1Density_nonneg r
  empty := actualU1_empty_unit r
  vacuumRank := actualU1Law_sector_zero r
  invariant := actualU1Law_invariant r
  source := actualU1_source_transfer r
  change := originalProduct_covariant r
  saturation := originalProduct_nonzero_iff r
  firstDegree := fun U h => originalProduct_detects r U h rfl
  threshold := originalProduct_below r
  strata := originalSector_measurable r
  index := fun U h => ⟨originalAxial_trace h,originalIndex_even h,originalIndex_bound r U h⟩
  barriers := original_off_barriers r
  flags := actualU1_flagged_sectors r
  contacts := originalProduct_contact r
  separated := actualU1_separated_zero r
  units := actualU1_equation_gluino r
  axial := fun _ h => originalAxial_berezin h
  invertibleContact := original_corrected_span r
  localWard := originalCorrected_local r
  localSupport := axialContact_off r

theorem actualU1_every_finite_stage (s : ActualU1FiniteStages) (j : ℕ) :
    OriginalU02Law (s j) ∧ ∀ q, actualU1CutoffSource s j q =
      rowMean (s j).beta (fun _ => 1)
        (fun U => tupleRows (q.rows (tupleConfig (s j).geometry.n U))) :=
  ⟨actualU1_original_finite_law _,actualU1_cutoff_transfer s j⟩

end XuGap

#print axioms XuGap.actualU1_original_finite_law
#print axioms XuGap.actualU1_every_finite_stage
