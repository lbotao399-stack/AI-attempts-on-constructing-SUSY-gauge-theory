import PlaneLayer
import CrossChannel

/-! # Positivity of the actual double integral from one-particle crossing factors -/
namespace Paper.Reflection
open Matrix Occupied YM.CF YM.CF.Fock YM.CF.Reflect NormedSpace MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace BoundedContinuousFunction ComplexOrder
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {D n : Type*} [TopologicalSpace D] [CompactSpace D] [LinearOrder n] [Fintype n]
variable [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]

theorem weighted_cloud_nonneg (V : UNI n) {S : Finset n} {b : Bool}
    (v : Finset n) (p : twist V (cutM vᶜ) = cutM v)
    (q : twist V (cutM S) = cutM Sᶜ) (μ : Measure D) [IsFiniteMeasure μ]
    {F L R : CBox D n} (hF : Hut S b F) (hL : Hut S false L) (hR : Hut S false R)
    {C : CSeat D n} (hC : Faced V S C) (w : D → ℝ) (hw : Continuous w) :
    0 ≤ ∫ z : D × D, ((w z.1 : ℂ) * w z.2) *
      ((tile V b F * exp (YM.CF.Reflect.opposite V L + direct L + C) *
        exp (YM.CF.Reflect.opposite V R + direct R)) z) v v ∂μ.prod μ := by
  let A : CBox D n := BoundedContinuousFunction.mkOfCompact
    ⟨fun X => w X • F X,hw.smul F.continuous⟩
  have hA : Hut S b A := by
    intro X
    change Sector S b (w X • F X)
    rw [← Complex.coe_smul]
    exact (hF X).scale _
  refine le_of_le_of_eq (cloud_transfer_nonneg V v p q μ hA hL hR hC) ?_
  unfold YM.CF.Reflect.factor
  apply integral_congr_ae
  filter_upwards with z
  rw [cloud_transfer_apply,cloud_transfer_apply]
  have he : ∀ X, A X = w X • F X := fun X => rfl
  rw [he,he,theta_rsmul]
  simp only [smul_mul_assoc,mul_smul_comm,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  ring

variable {N : ℕ+} (cut : Lattice N) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (hN : Even N.val) {b : Bool}
variable (O : GaugeField (N*2) → Grassmann N)
    (hO : Continuous fun U => rawSource (physicalJ N) (physicalJ_skew N) (O U))
    (F : GaugeField (N*2) → CBox (GaugeField (N*2)) (Component N))
    (hF : ∀ G, Hut (timeSide N) b (F G))
    (hpair : ∀ G X Y, rawSource (physicalJ N) (physicalJ_skew N) (O (splice G X Y)) =
      chord b • (theta (reflectionUnit cut) (F G Y) * F G X))

include hc hN hO hF hpair in
theorem thermal_paired_nonneg (u : ℝ) (hu : 0 ≤ u) (k : ℕ)
    (hcross : ∀ G : GaugeField (N*2), ∃ C : CSeat (GaugeField (N*2)) (Component N),
      Faced (reflectionUnit cut) (timeSide N) C ∧ ∀ X Y,
        let P := cutM (timeSide N)
        let Q := cutM (timeSide N)ᶜ
        let H := hermitianWilson cut (fermionLinks (splice G X Y))
        C (X,Y) = dg (Q*H*P) + dg (star (Q*H*P))) :
    0 ≤ ∫ U, (reflectedWeight β c cut u k U : ℂ) * thermalReading cut U u (O U)
      ∂gaugeMeasure (N*2) := by
  let μ := gaugeMeasure (N*2)
  let f := fun U => (reflectedWeight β c cut u k U : ℂ) * thermalReading cut U u (O U)
  have hf : Continuous f := (Complex.continuous_ofReal.comp (reflectedWeight_continuous β hc cut u k)).mul
    (thermal_seat_continuous cut u O hO)
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [splice_integral f hi]
  apply integral_nonneg
  intro G
  obtain ⟨C,hC,he⟩ := hcross G
  let w := fun X => sideWeight β c G X * halfWeight cut u k X
  have hw : Continuous w := (sideWeight_continuous β hc G).mul (halfWeight_continuous cut u k)
  have hp := weighted_cloud_nonneg (reflectionUnit cut) (referenceSet N)
    (reflectionUnit_reference cut) (reflectionUnit_side cut hN) μ (hF G)
    (halfLayer_sector cut u) seedLayer_sector
    (hC.raise (u/2) (div_nonneg hu (by norm_num))) w hw
  have h0 : 0 ≤ (planeWeight β c G : ℂ) := Complex.zero_le_real.mpr (planeWeight_nonneg β hc G)
  refine le_of_le_of_eq (mul_nonneg h0 hp) ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold f
  rw [cloud_seat cut u hN G z.1 z.2 (F G) _ (hpair G z.1 z.2) C (he _ _),
    reflectedWeight_splice β hc]
  unfold w
  push_cast
  ring

end
end Paper.Reflection
