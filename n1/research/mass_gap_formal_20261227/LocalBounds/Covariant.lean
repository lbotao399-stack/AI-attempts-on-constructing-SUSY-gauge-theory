import LocalBounds.ConeRead
import LocalBounds.MovingCuts
import LocalBounds.Quadratic
import LocalBounds.DualAction

/-!
# Covariance from real compact axial tests

No smooth density assumption. The scalar reference measure and the
multiplicity Hilbert space need not have any Lorentz action. Only the
spectral label space has a measurable action. The proof recovers its
quadratic transport identity from the action on physical vectors.
-/
noncomputable section
open Filter Topology MeasureTheory Set Classical
open scoped InnerProductSpace ENNReal
namespace XuGap
open Spectral Compose
open Continuum (Fields Sector Motion Generators Currents hookTests Packet)

set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 5500
variable {H X Z Y Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace X] {η : Measure X} {S : Model H η}
    [MeasurableSpace Z] {μ : Measure Z} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {W : H →L[ℂ] Lp Y 2 μ} {k : Z → Four} {E : ℝ}
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}
    {φ : Fields m hookTests Λ}

/-- The quadratic measure of a bounded set equals the squared norm of
a projection of a genuine finite-energy column. -/
theorem Compose.quad_mass (C : Currents φ) (link : intertwines S W k)
    (hk : MeasurableEmbedding k) (null : ∀ z, k z ∈ nullPart)
    (norm : ∀ v, ‖W v‖ = ‖S.proj nullPart v‖)
    (cut : ∀ t, 0 < t → s.P t = S.P t)
    (he : 0 < E) (v : D2.V) {K : Set Z} (hK : MeasurableSet K)
    (le : ∀ z ∈ K, (k z).1 ≤ E) :
    densityMeasure μ (fun z => D2.quad (axialAmp C W k z) v) K =
      ENNReal.ofReal (‖S.proj (k '' K) (axialVector C E v)‖^2) := by
  have hl : k '' K ⊆ nullPart := by rintro _ ⟨z,_,rfl⟩; exact null z
  have hproj := hk.measurableSet_image' hK
  have n := norm (S.proj (k '' K) (axialVector C E v))
  rw [S.inter meas_null hproj,inter_eq_self_of_subset_right hl] at n
  rw [densityMeasure,withDensity_apply _ hK,← lintegral_indicator hK,← n,fibre_norm]
  apply lintegral_congr_ae
  filter_upwards [link _ hproj (axialVector C E v),axial_direction C link cut he v] with z h hz
  have hm : k z ∈ k '' K ↔ z ∈ K := hk.injective.mem_set_image
  by_cases hKz : z ∈ K
  · rw [h,if_pos (hm.mpr hKz),hz,if_pos (le z hKz),Set.indicator_of_mem hKz]
    rfl
  · rw [h,if_neg (mt hm.mp hKz)]
    simp [hKz]

variable {G : Type*} [Group G] [MeasurableSpace G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {R : G → D2.V ≃L[ℝ] D2.V}

theorem Compose.axial_covariant (g : Generators m) (C : Currents φ)
    (B : Boosts S) (agree : ∀ t, 0 < t → m.tr t = B.tr t)
    (link : intertwines S W k) (hk : MeasurableEmbedding k) (null : ∀ z, k z ∈ nullPart)
    (norm : ∀ v, ‖W v‖ = ‖S.proj nullPart v‖)
    (comp : ∀ h n v, R (h * n) v = R n (R h v))
    (meas : ∀ v, Measurable (fun h => R h v))
    (dual : ∀ h z v, nullFreq (k (h • z)) v = nullFreq (k z) (R h v))
    (T : G → H ≃ₗᵢ[ℂ] H) (motion : ∀ h x v, m.U x (T h v) = T h (m.U (R h x) v))
    (field : ∀ h, ∃ a b : Packet, ∀ v n,
      T h (axialTest C (a.probe hookTests n) (R h v)) =
        axialTest C (b.probe hookTests n) v) :
    D2.Covariant μ R (axialAmp C W k) := by
  have mq (v : D2.V) : Measurable (fun z => D2.quad (axialAmp C W k z) v) :=
    quad_measurable C W hk.measurable measurable_id (measurable_const (a := v))
  refine ⟨comp,mq,fun v => quad_measurable C W hk.measurable measurable_snd
    ((meas v).comp measurable_fst),?_⟩
  have action := full_action B agree
  have cut (t : ℝ) (ht : 0 < t) := physical_cut g B action ht.le
  have mt (h : G) : Measurable (fun z : Z => h • z) := measurable_const.smul measurable_id
  intro h v
  obtain ⟨a,b,f⟩ := field h
  refine weighted_transport (mt h) (mq _) (mq _)
    (two_cut_map hk.measurable (mt h) (mt h⁻¹) (inv_smul_smul h) ?_)
  intro E he K hK le le'
  let K' := (fun z : Z => h • z) ⁻¹' K
  have hK' := mt h hK
  rw [quad_mass C link hk null norm cut he _ hK' le',quad_mass C link hk null norm cut he _ hK le]
  have onto : Function.Surjective (fun z : Z => h • z) :=
    fun z => ⟨h⁻¹ • z,smul_inv_smul h z⟩
  have trans (x : H) : T h (S.proj (k '' K') x) = S.proj (k '' K) (T h x) := by
    have p := projection_transform action (R h) (T h) (motion h) (hk.measurableSet_image' hK) x
    rw [image_step onto _ (dual h) K] at p
    exact p
  have left : k '' K' ⊆ low E := by rintro _ ⟨z,hz,rfl⟩; exact le' z hz
  have right : k '' K ⊆ low E := by rintro _ ⟨z,hz,rfl⟩; exact le z hz
  have h₁ := axial_transform C a b _ _ (T h) (f v) he (cut _ he)
    (hk.measurableSet_image' hK') (hk.measurableSet_image' hK) left right trans
  rw [← h₁,(T h).norm_map]

#print axioms XuGap.Compose.quad_mass
#print axioms XuGap.Compose.axial_covariant
end XuGap
