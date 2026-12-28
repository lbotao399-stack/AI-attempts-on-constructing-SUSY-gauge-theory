import PairAngles
import MagneticReading

/-!
# The Wilson remainder on each external energy band

The majorant may depend on direction. Its angular integral must tend to
zero. This hypothesis controls integrability near equal time as well as
the operator norm of the averaged error.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} {C : MultipletChart Z₀ F}
    {G E D Y : Type} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [AddCommGroup Y] [Module ℂ Y]
    (R : NeutralRing G E D Y) (P : PairOrbit G) (d : ℝ)
    (u : H →L[ℂ] H) (A : E →ₗ[ℂ] H →L[ℂ] H) (x : ℝ → E)

def angular_mean (C : MultipletChart Z₀ F) (φ : V) (d t : ℝ) :=
  ∫ w, angular_pair C φ d t w ∂direction_law

def directional_error (C : MultipletChart Z₀ F) (φ : V) (R : NeutralRing G E D Y)
    (P : PairOrbit G) (d : ℝ) (u : H →L[ℂ] H) (A : E →ₗ[ℂ] H →L[ℂ] H) (x : ℝ → E) : Prop :=
  ∃ r : ℝ → G → ℝ, Tendsto (fun t => ∫ g, r t g ∂R.μ) atTop (𝓝 0) ∧
    ∀ᶠ t in atTop, Integrable (r t) R.μ ∧
      ∀ᵐ g ∂R.μ, ‖angular_pair C φ d t (P.direction g) - (u + A (R.act g (x t)))‖ ≤ r t g

theorem directional_power {c δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ t in atTop, ∀ᵐ g ∂R.μ,
       ‖angular_pair C φ d t (P.direction g) - (u + A (R.act g (x t)))‖ ≤ c * Real.exp (-δ*t)) :
    directional_error C φ R P d u A x := by
  letI := R.probability
  refine ⟨fun t _ => c * Real.exp (-δ*t), ?_, ?_⟩
  · have ht : Tendsto (fun t : ℝ => -δ*t) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hd)).mpr tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp ht).const_mul c
  filter_upwards [h] with t ht
  exact ⟨integrable_const _,ht⟩

variable [MeasurableMul₂ G] [MeasurableInv G] [NormedSpace ℝ E] [FiniteDimensional ℂ E]

theorem directional_estimate (s : PointScalar F φ) (t : ℝ) {r : G → ℝ}
    (hr : Integrable r R.μ)
    (h : ∀ᵐ g ∂R.μ, ‖angular_pair C φ d t (P.direction g) - (u + A (R.act g (x t)))‖ ≤ r g) :
    Integrable (angular_pair C φ d t) direction_law ∧
    ‖angular_mean C φ d t - (u + A (R.average (x t)))‖ ≤ ∫ g, r g ∂R.μ := by
  letI := R.left
  letI := R.probability
  have e := orbit_probability R.μ P
  have m := angular_measurable C s d t
  rw [← e] at m
  let a := angular_pair C φ d t ∘ P.direction
  let k := fun g => u + A (R.act g (x t))
  have hi : Integrable (fun g => A (R.act g (x t))) R.μ :=
    (LinearMap.toContinuousLinearMap A).integrable_comp (R.integrable _)
  have hk : Integrable k R.μ := (integrable_const u).add hi
  have ha : Integrable (fun g => a g - k g) R.μ :=
    hr.mono' ((m.comp_measurable P.measurable).sub hk.aestronglyMeasurable) h
  have ham : Integrable a R.μ := by
    change Integrable (a - k) R.μ at ha
    simpa only [sub_add_cancel] using ha.add hk
  constructor
  · rw [← e]
    exact (integrable_map_measure m P.measurable.aemeasurable).mpr ham
  have hu : u + A (R.average (x t)) = ∫ g, k g ∂R.μ := by
    unfold k
    rw [R.test_average,integral_add (integrable_const _) hi]
    simp
  unfold angular_mean
  rw [← e,integral_map P.measurable.aemeasurable m,hu]
  change ‖(∫ g, a g ∂R.μ) - ∫ g, k g ∂R.μ‖ ≤ _
  rw [← integral_sub ham hk]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae ha.norm hr h)

theorem directional_limit (s : PointScalar F φ) (h : directional_error C φ R P d u A x) :
    (∀ᶠ t in atTop, Integrable (angular_pair C φ d t) direction_law) ∧
    Tendsto (fun t => angular_mean C φ d t - (u + A (R.average (x t)))) atTop (𝓝 0) := by
  obtain ⟨r,hr,b⟩ := h
  have a := b.mono fun t ht => directional_estimate R P d u A x s t ht.1 ht.2
  exact ⟨a.mono fun _ h => h.1,squeeze_zero_norm' (a.mono fun _ h => h.2) hr⟩

#print axioms XuGap.EnergyUnits.directional_power
#print axioms XuGap.EnergyUnits.directional_estimate
#print axioms XuGap.EnergyUnits.directional_limit
end EnergyUnits
end XuGap
