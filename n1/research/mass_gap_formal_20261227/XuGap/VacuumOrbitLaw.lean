import XuGap.VacuumContinuity

/-!
# The physical Lorentz orbit of the four differentiated spectral amplitudes
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} {a : MultipletLabels X F}
    {E : ℝ}

variable [IsTopologicalGroup L] [MeasurableSpace L] [BorelSpace L]
    (b : AxialSpin a)

variable {J : Momentum → WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] EuclideanSpace ℂ AxialIndex}

theorem axialWeight_continuous (J : Momentum → WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ]
    EuclideanSpace ℂ AxialIndex) (k : Momentum) : Continuous (axialWeight J k) :=
  (weyl_pair_continuous (J k)).norm.pow 2

theorem weight_measurable {P R D : Type} [MeasurableSpace P] [MeasurableSpace D]
    [TopologicalSpace R] [TopologicalSpace.MetrizableSpace R] [MeasurableSpace R]
    [SecondCountableTopology R] [OpensMeasurableSpace R]
    (s : P → R → ℝ) (hc : ∀ p, Continuous (s p)) (hm : ∀ r, Measurable fun p => s p r)
    {p : D → P} (hp : Measurable p) {r : D → R} (hr : Measurable r) :
    Measurable fun x => s (p x) (r x) := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun r p => s p r) hc hm
  exact h.comp (hr.prodMk hp)

theorem AxialSpin.joint (h : a.Fiber J) (v : WeylPair × WeylPair) :
    Measurable fun x : L × Momentum => axialWeight J (X.action.four x.1 x.2) (b.row x.1 v) := by
  have hr : Measurable fun x : L × Momentum => b.row x.1 v :=
    (b.cont_row v).measurable.comp measurable_fst
  exact weight_measurable (axialWeight J) (axialWeight_continuous J)
    (fun r => h.1 r.1 r.2) b.motion_measurable hr

def AxialSpin.orbit (h : a.Fiber J) :
    SpectralOrbit L a.axialMeasure (axialWeight J) where
  act := X.action.four
  row := b.row
  act_mul := X.action.four_mul
  row_mul := b.row_mul
  nonneg _ _ := sq_nonneg _
  cont := axialWeight_continuous J
  cr := b.row_cont
  base _ := h.1 _ _
  joint := b.joint h
  cov g r := a.axial_covariance h (b.field g r.1 r.2)

theorem AxialSpin.cover (h : a.Fiber J) : SpinCover (b.orbit h) where
  covers M hm := by
    obtain ⟨g,hg⟩ := b.covers M hm
    refine ⟨g,fun u z => ?_⟩
    change (b.spin g u,dottedMap (b.spin g) z) = _
    rw [hg]
  one := b.row_one
  symbol g k r := b.symbol g k r.1 r.2

variable [LocallyCompactSpace L] [SecondCountableTopology L]

include b in
theorem AxialSpin.no_light (z : WeylPair) :
    a.spectral (F.rightHook.axialCurl z) {k | massPolynomial k = 0} = 0 ∧
    a.spectral (F.leftHook.axialCurl z) {k | massPolynomial k = 0} = 0 := by
  obtain ⟨J,h⟩ := a.axial_frame
  exact a.curl_null h ((b.cover h).longitudinal Measure.haar) z

#print axioms XuGap.axialWeight_continuous
#print axioms XuGap.weight_measurable
#print axioms XuGap.AxialSpin.joint
#print axioms XuGap.AxialSpin.cover
#print axioms XuGap.AxialSpin.no_light

end XuGap
