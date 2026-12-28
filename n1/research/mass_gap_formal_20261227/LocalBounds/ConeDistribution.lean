import LocalBounds.ConeCoeffs

/-!
# Conditional amplitudes from the original scalar joint chart

No disintegration of the original, possibly non-standard, measurable
space is assumed. All conditional laws are for Light × Column4, using
the actual columns of the same currents on the same energy bands.
-/
noncomputable section
open MeasureTheory Filter Set Topology Classical
open scoped InnerProductSpace ENNReal
namespace XuGap
open Compose Spectral
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5400

open Continuum (Fields Motion Currents hookTests)
variable {H X Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {η : Measure X} (S : Model H η)

def Compose.scalarChart : H →L[ℂ] Lp ℂ 2 η :=
  S.W.toLinearIsometry.toContinuousLinearMap

theorem Compose.scalar_link : intertwines S (scalarChart S) S.k :=
  fun _ h v => S.proj_apply h v

theorem Compose.projection_integral {K : Set Four} (hk : MeasurableSet K) (x : H) :
    ENNReal.ofReal (‖S.proj K x‖^2) =
      ∫⁻ a in S.k ⁻¹' K, ENNReal.ofReal (‖S.W x a‖^2) ∂η := by
  rw [← S.W.norm_map (S.proj _ _),fibre_norm,← lintegral_indicator (S.measurable hk)]
  apply lintegral_congr_ae
  filter_upwards [S.proj_apply hk x] with a h
  rw [h]
  by_cases ha : S.k a ∈ K <;> simp [ha]

variable [CompleteSpace H] {U : Submodule ℂ H} {s : Continuum.Sector U}
    {m : Motion s} {φ : Fields m hookTests Λ} (C : Currents φ)

def Compose.bandColumns (n : ℕ) (x : X) : Column4 :=
  fun i => S.W (axialColumn C i (level n)) x

theorem Compose.band_columns_measurable (n : ℕ) : Measurable (bandColumns S C n) :=
  measurable_pi_lambda _ fun i => (Lp.stronglyMeasurable
    (S.W (axialColumn C i (level n)))).measurable

theorem Compose.band_columns_finite (n : ℕ) : costMass η (bandColumns S C) n < ∞ :=
  square_cost_finite fun i => S.W (axialColumn C i (level n))

def Compose.columnScale := coneScale (costMass η (bandColumns S C))

def Compose.jointColumns := sampleMeasure η S.k (bandColumns S C) (columnScale S C)

theorem Compose.joint_columns_finite : IsFiniteMeasure (jointColumns S C) :=
  sample_finite _ (band_columns_measurable S C) (band_columns_finite S C)

attribute [local instance] joint_columns_finite

abbrev Compose.AxialSpace := ConeSpace (jointColumns S C)

def Compose.conditionalColumns (p : Light) : Fin 4 → AxialSpace S C :=
  fibreBasis (jointColumns S C) (columnScale S C) p

def Compose.conditionalAmp (p : Light) : D2.V →L[ℝ] AxialSpace S C :=
  tangent (conditionalColumns S C p)

theorem Compose.column_integral {w : Light → Column4} (hw : Measurable w) :
    (∫⁻ p, ENNReal.ofReal (‖response (w p) (conditionalColumns S C p)‖^2)
      ∂(jointColumns S C).fst) =
    ∫⁻ a in S.k ⁻¹' nullPart, ENNReal.ofReal (‖response (w (toLight (S.k a)))
      (chosenVector S.k (bandColumns S C) a)‖^2) ∂η := by
  unfold conditionalColumns
  rw [fibre_integral _ _ hw]
  exact sample_identity S.measurable (band_columns_measurable S C) (cone_scale_pos _) hw

theorem Compose.conditional_measurable {A : Type*} [MeasurableSpace A]
    {p : A → Light} (hp : Measurable p) {v : A → D2.V} (hv : Measurable v) :
    Measurable (fun x => D2.quad (conditionalAmp S C (p x)) (v x)) := by
  have h := fibre_response_measurable (jointColumns S C) (columnScale S C) hp
    (real_coeffs_measurable.comp hv)
  simp only [Function.comp_def,real_response] at h
  exact h

theorem Compose.unfiltered_direction (cut : ∀ t, 0 < t → s.P t = S.P t) {E : ℝ}
    (he : 0 < E) (v : D2.V) :
    ∀ᵐ a ∂η, S.W (axialVector C E v) a =
      if (S.k a).1 ≤ E then tangent (chosenVector S.k (bandColumns S C) a) v else 0 :=
  axial_direction C (scalar_link S) cut he v

theorem Compose.conditional_mass (cut : ∀ t, 0 < t → s.P t = S.P t)
    {E : ℝ} (he : 0 < E) (v : D2.V) {K : Set Light} (hK : MeasurableSet K)
    (le : ∀ z ∈ K, z.val.1 ≤ E) :
    densityMeasure (jointColumns S C).fst (fun p => D2.quad (conditionalAmp S C p) v) K =
      ENNReal.ofReal (‖S.proj ((fun p : Light => p.val) '' K) (axialVector C E v)‖^2) := by
  let w : Light → Column4 := K.indicator (fun _ => realCoeffs v)
  have mw : Measurable w := measurable_const.indicator hK
  rw [densityMeasure,withDensity_apply _ hK,← lintegral_indicator hK]
  refine Eq.trans ?_ ((column_integral S C mw).trans ?_)
  · apply lintegral_congr
    intro p
    by_cases hp : p ∈ K
    · rw [Set.indicator_of_mem hp,show w p = realCoeffs v from Set.indicator_of_mem hp _,
        real_response]
      rfl
    · rw [Set.indicator_of_not_mem hp,show w p = 0 from Set.indicator_of_not_mem hp _,zero_response]
      simp
  let L := (fun p : Light => p.val) '' K
  have mL : MeasurableSet L := light_embedding.measurableSet_image' hK
  have within : L ⊆ nullPart := by rintro y ⟨z,_,rfl⟩; exact z.property
  have keep : S.proj nullPart (S.proj L (axialVector C E v)) =
      S.proj L (axialVector C E v) := by
    rw [S.inter meas_null mL,inter_eq_self_of_subset_right within]
  rw [← keep,projection_integral S meas_null]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (S.measurable meas_null),
    ae_restrict_of_ae (S.proj_apply mL (axialVector C E v)),
    ae_restrict_of_ae (unfiltered_direction S C cut he v)] with a ha proj col
  have ha' : S.k a ∈ nullPart := ha
  have test : S.k a ∈ L ↔ toLight (S.k a) ∈ K := by
    have ht : (toLight (S.k a)).val ∈ L ↔ toLight (S.k a) ∈ K :=
      light_embedding.injective.mem_set_image
    rwa [to_light_val ha'] at ht
  by_cases hp : toLight (S.k a) ∈ K
  · have hb := le _ hp
    rw [to_light_val ha'] at hb
    rw [show w (toLight (S.k a)) = realCoeffs v from Set.indicator_of_mem hp _,
      real_response,proj,if_pos (test.mpr hp),col,if_pos hb]
  · rw [show w (toLight (S.k a)) = 0 from Set.indicator_of_not_mem hp _,zero_response,
      proj,if_neg (mt test.mp hp)]

#print axioms XuGap.Compose.scalar_link
#print axioms XuGap.Compose.projection_integral
#print axioms XuGap.Compose.band_columns_measurable
#print axioms XuGap.Compose.band_columns_finite
#print axioms XuGap.Compose.joint_columns_finite
#print axioms XuGap.Compose.column_integral
#print axioms XuGap.Compose.conditional_measurable
#print axioms XuGap.Compose.unfiltered_direction
#print axioms XuGap.Compose.conditional_mass
end XuGap
