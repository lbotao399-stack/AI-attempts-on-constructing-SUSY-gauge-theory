import XuGap.VacuumCurls

/-!
# Both axial curls have zero null-cone measure, including at the origin
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

variable {J : Momentum → WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] EuclideanSpace ℂ AxialIndex}

theorem MultipletLabels.curl_density (h : a.Fiber J)
    (g : ∀ᵐ k ∂a.axialMeasure, massPolynomial k = 0 → ∀ w u z : WeylPair,
      J k (nullRow k w) z = 0 ∧ J k u (conj (nullRow k w)) = 0) (z : WeylPair) :
    ∀ᵐ k ∂a.axialMeasure, massPolynomial k = 0 →
      a.density a.axialMeasure (F.rightHook.axialCurl z) k = 0 ∧
      a.density a.axialMeasure (F.leftHook.axialCurl z) k = 0 := by
  filter_upwards [h.2,g,
    a.double_direction (F.axialTest (spinUnit 1) z) (F.axialTest (spinUnit 0) z)
      (spinUnit 0) z (spinUnit 1) z,
    a.double_direction (F.axialTest z (spinUnit 1)) (F.axialTest z (spinUnit 0))
      z (spinUnit 0) z (spinUnit 1)] with k hk hg hr hl
  intro hm
  rw [(F.curl_directions z).1,(F.curl_directions z).2]
  refine ⟨hr ?_,hl ?_⟩
  · have e := hk (nullRow k z) z
    rw [(hg hm z z z).1,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),nullRow_decompose,
      map_sub,LinearMap.sub_apply,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply] at e
    exact e
  have e := hk z (conj (nullRow k (conj z)))
  rw [(hg hm (conj z) z z).2,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    nullRow_conjugate,map_sub,map_smul,map_smul] at e
  exact e

theorem MultipletLabels.spectral_null {v : V} (h : v ∈ a.controlled a.axialMeasure)
    (g : ∀ᵐ k ∂a.axialMeasure, massPolynomial k = 0 → a.density a.axialMeasure v k = 0) :
    a.spectral v {k | massPolynomial k = 0} = 0 := by
  have hm := measurableSet_eq_fun massPolynomial_cont.measurable
    (measurable_const (a := (0:ℝ)))
  rw [← a.density_eq a.axialMeasure ((a.control_iff _ _).mp h),spectralDensity,
    withDensity_apply _ hm]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero_fun
  filter_upwards [ae_restrict_of_ae g,ae_restrict_mem hm] with k hg hk
  exact (congrArg ENNReal.ofReal (hg hk)).trans ENNReal.ofReal_zero

theorem MultipletLabels.curl_null (h : a.Fiber J)
    (g : ∀ᵐ k ∂a.axialMeasure, massPolynomial k = 0 → ∀ w u z : WeylPair,
      J k (nullRow k w) z = 0 ∧ J k u (conj (nullRow k w)) = 0) (z : WeylPair) :
    a.spectral (F.rightHook.axialCurl z) {k | massPolynomial k = 0} = 0 ∧
    a.spectral (F.leftHook.axialCurl z) {k | massPolynomial k = 0} = 0 := by
  have b := a.curl_density h g z
  exact ⟨a.spectral_null (a.curl_control z).1 (b.mono fun _ hb hm => (hb hm).1),
    a.spectral_null (a.curl_control z).2 (b.mono fun _ hb hm => (hb hm).2)⟩

#print axioms XuGap.MultipletLabels.curl_density
#print axioms XuGap.MultipletLabels.spectral_null
#print axioms XuGap.MultipletLabels.curl_null

end XuGap
