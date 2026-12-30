import FiniteTargetMajorana

/-! Exact normalized finite Paper.Target expectation of translated Grassmann
observables. The same β, same cutoff c, same original signed denominator, and
same antiperiodic seam are used on both sides. This is a torus statement. It is
not a statement that nonperiodized Euclidean compact tests can cross the seam
without a sign, nor a statement about unaveraged canonical contact terms. -/
set_option autoImplicit false
noncomputable section
open Paper Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace Step17Prep.Finite
variable {N : ℕ+}

/-- Actual quadratic Gaussian exponent changes by its signed substitution. -/
theorem gaussian_signed (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N) :
    signedSubst cut μ (gaussian (onSpin chargeConj * overlap cut (translateGauge (unitStep μ) U))) =
      gaussian (onSpin chargeConj * overlap cut U) := by
  have hquad : signedSubst cut μ ((1/2 : ℂ) • ∑ p, ∑ q,
      (onSpin chargeConj * overlap cut (translateGauge (unitStep μ) U) : FieldOp N) p q • (gluino p * gluino q)) =
      (1/2 : ℂ) • ∑ p, ∑ q,
      (onSpin chargeConj * overlap cut U : FieldOp N) p q • (gluino p * gluino q) := by
    rw [map_smul]
    congr 1
    simp only [map_sum, map_smul, map_mul, signedSubst_gluino]
    -- Reindex both independent literal slots by the same permutation.
    conv_rhs => rw [← Equiv.sum_comp (componentTranslation (unitStep μ))]
    apply Finset.sum_congr rfl
    intro p hp
    conv_rhs => rw [← Equiv.sum_comp (componentTranslation (unitStep μ))]
    apply Finset.sum_congr rfl
    intro q hq
    rw [smul_mul_smul_comm, ← mul_smul, majorana_slot]
    congr 1
    ring
  unfold gaussian
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul,map_pow,hquad]

/-- Exact finite-Haar integration under the actual link permutation. -/
theorem integral_translateGauge (d : Paper.Lattice N) (G : GaugeField N → ℂ) :
    (∫ U, G (translateGauge d U) ∂gaugeMeasure N) = ∫ U, G U ∂gaugeMeasure N := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Paper.Lattice N × Fin 4 => SU2) (linkTranslation d).symm
  have he : ⇑e = translateGauge d := by
    funext U j
    rw [show ⇑e = ⇑((linkTranslation d).symm.piCongrLeft (fun _ => SU2)) from rfl,
      Equiv.piCongrLeft_apply]
    simp
    rfl
  have hpres : MeasurePreserving e (gaugeMeasure N) (gaugeMeasure N) := by
    rw [he]
    exact translateGauge_preserving d
  rw [← he]
  exact hpres.integral_comp' G

/-- Same opposite seam as `Paper.latticeIntegral` in every coordinate. -/
def targetCut (N : ℕ+) : Paper.Lattice N := fun _ => ((N.val/2 : ℕ) : ZMod N.val)

/-- A unit translation of an arbitrary observable, with the physical link move
and signed gluino substitution. No assumptions on its parity or factorization. -/
def translatedObservable (μ : Fin 4) (O : GaugeField (N*2) → Grassmann N) :
    GaugeField (N*2) → Grassmann N := fun U =>
  signedSubst (targetCut N) μ (O (translateGauge (fineDisplacement (unitStep μ)) U))

/-- Literal signed integral covariance before dividing, using the actual Haar,
Wilson weight, Majorana Gaussian, and Berezin measure. -/
theorem latticeIntegral_translate (β : ℝ) (c : SU2 → ℝ) (μ : Fin 4)
    (O : GaugeField (N*2) → Grassmann N) :
    latticeIntegral β c (translatedObservable μ O) = latticeIntegral β c O := by
  let d := fineDisplacement (unitStep μ : Paper.Lattice N)
  let G : GaugeField (N*2) → ℂ := fun U => wilsonWeight β c U *
    berezin (gaussian (onSpin chargeConj * overlap (targetCut N) (fermionLinks U)) * O U)
  change (∫ U, wilsonWeight β c U * berezin (gaussian (onSpin chargeConj *
    overlap (targetCut N) (fermionLinks U)) * translatedObservable μ O U) ∂gaugeMeasure (N*2)) =
    ∫ U, G U ∂gaugeMeasure (N*2)
  rw [← integral_translateGauge d G]
  apply integral_congr_ae
  filter_upwards [] with U
  unfold G translatedObservable d
  rw [wilsonWeight_translate, fermionLinks_translate, ← gaussian_signed (targetCut N) μ (fermionLinks U),
    ← map_mul, signed_berezin]

/-- Exact normalized expectation; denominator is the same on both sides, not
an unrelated positive normalization. No nonzero-denominator claim is made. -/
theorem expectation_translate (β : ℝ) (c : SU2 → ℝ) (μ : Fin 4)
    (O : GaugeField (N*2) → Grassmann N) :
    expectation β c (translatedObservable μ O) = expectation β c O := by
  unfold expectation
  rw [latticeIntegral_translate]

#print axioms gaussian_signed
#print axioms integral_translateGauge
#print axioms latticeIntegral_translate
#print axioms expectation_translate
end Step17Prep.Finite
