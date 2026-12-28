import XuGap.SmallSpatial

/-!
# Locality at physical radius 2r/E and strictness on the original cutoff
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P D : ℝ → H →L[ℂ] H} {Ω : H} {R C : ℝ}
  {p : ∀ E : LiftEnergy, LiftCuts (P E.val) Ω}
  {T : SpatialSpectrum H} {S : Submodule ℂ H}

/-- The inputs in physical units. Compact smears use an arbitrary time
test in [-s,s] and a spatial mollifier of radius strictly less than s. -/
structure LocalPoint (R : ℝ) (p : ∀ E : LiftEnergy, LiftCuts (P E.val) Ω)
    (T : SpatialSpectrum H) (S : Submodule ℂ H) (D : ℝ → H →L[ℂ] H) where
  origin : T.U 0 = 1
  band : ∀ E : ℝ, 0 < E → P E * D E * P E = D E
  growth : ∃ (B : ℝ) (m : ℕ), 0 ≤ B ∧ ∀ E : ℝ, 0 < E → ‖D E‖ ≤ B * (1+E)^m
  net : ℝ → StarSubalgebra ℂ (H →L[ℂ] H)
  observations : ∀ (b : ContDiffBump (0:ℝ)), 4*1*b.rOut ≤ 1 →
    ∀ E : LiftEnergy, ∀ s : ℝ, 0 < s → E.val * (2*s) ≤ 1 →
      EvenLocalBand R b E.val (2*s) (P E.val) Ω (net (2*s))
  smears : ∀ E : LiftEnergy, ∀ s : ℝ, 0 < s → ∀ f : TimeTest, ∀ hf : shortSupport s f,
    PairedSmears T s S (net (2*s)) (P E.val) Ω
      (physicalColumn E (p E) D f) (physicalColumn E (p E) D hf.dagger Ω)

variable (a : LocalPoint R p T S D) (hd : ∀ E : ℝ, 0 < E → IsSelfAdjoint (D E))

include a hd in
theorem LocalPoint.localized :
    ShrinkingLocal approachZero R p (scaledField D) := by
  intro b hb r hr hr' f hf
  apply Eventually.of_forall
  intro E
  have he := E.property.1
  have hs : 0 < r/E.val := div_pos hr he
  have e : E.val * (2*(r/E.val)) = 1 * (2*r) := by field_simp
  refine ⟨a.net (2*(r/E.val)),?_,?_⟩
  · have h := a.observations b hb E _ hs (by rw [e,one_mul]; exact hr')
    unfold EvenLocalBand at h ⊢
    rwa [e] at h
  have k := a.smears E _ hs _ (hf.fifth E)
  rw [hf.fifth_star,physicalColumn_eq,physicalColumn_eq] at k
  simp_rw [scaledField_star hd]
  exact k.values T a.origin hs

include a hd in
theorem LocalPoint.strict (hc : 0 ≤ C)
    (low : ∀ E : ℝ, 0 < E → E ≤ 1/8 → ‖D E‖ ≤ C * E^5)
    (hv : Tendsto (fun E => ‖D E Ω‖ / E^5) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun E => ‖D E‖ / E^5) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨L,n,hl,h⟩ := scaledField_poly hc low a.band a.growth
  have u := uniform_graph_separation p h hl (scaledField_strict hd hv) (a.localized hd)
  apply from_lift
  simpa only [scaledField_norm,Nat.cast_zero,add_zero,one_mul,norm_zero] using u.norm

#print axioms XuGap.LocalPoint.localized
#print axioms XuGap.LocalPoint.strict

end XuGap
