import LocalBounds.ConeDistribution
import LocalBounds.SpinPhysical

/-!
# Null covariance and the complex two-direction read from one scalar chart

The sampled measure is built from the same axial columns for the two
arguments. We compare both spectral windows in the covariance proof.
No isometry onto a prescribed null-cone chart is an input.
-/
noncomputable section
open MeasureTheory Filter Set Topology Classical
open scoped InnerProductSpace ENNReal
namespace XuGap
open Compose Spectral
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5400

open D12.Canonical
open Continuum (Fields Motion Generators Charges Currents hookTests Packet)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] spinAct spin_measurable_action joint_columns_finite

variable {H X Λ V τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace X] {η : Measure X} {S : Model H η} {E : ℝ}
    {U : Submodule ℂ H} {s : Continuum.Sector U} {m : Motion s} {g : Generators m}
    {φ : Fields m hookTests Λ} {q : Charges g φ.grade}

theorem Compose.conditional_covariant (g : Generators m) (C : Currents φ) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (field : ∀ h, ∃ a b : Packet, ∀ v n,
      T h (axialTest C (a.probe hookTests n) (spinTest h v)) =
        axialTest C (b.probe hookTests n) v) :
    D2.Covariant (jointColumns S C).fst spinTest (conditionalAmp S C) := by
  let k : Light → Four := fun p => p.val
  have hk : MeasurableEmbedding k := light_embedding
  have mq (v : D2.V) : Measurable (fun p => D2.quad (conditionalAmp S C p) v) :=
    conditional_measurable S C measurable_id (measurable_const (a := v))
  refine ⟨spin_test_mul,mq,fun v => conditional_measurable S C measurable_snd
    ((measurable_spin_test v).comp measurable_fst),?_⟩
  have cut (t : ℝ) (ht : 0 < t) := physical_cut g B action ht.le
  have mt (h : SL2) : Measurable (fun z : Light => h • z) := measurable_const.smul measurable_id
  intro h v
  obtain ⟨a,b,f⟩ := field h
  refine weighted_transport (mt h) (mq _) (mq _)
    (two_cut_map hk.measurable (mt h) (mt h⁻¹) (inv_smul_smul h) ?_)
  intro E he K hK le le'
  let K' := (fun z : Light => h • z) ⁻¹' K
  have hK' := mt h hK
  rw [conditional_mass S C cut he _ hK' le',conditional_mass S C cut he _ hK le]
  have onto : Function.Surjective (fun z : Light => h • z) :=
    fun z => ⟨h⁻¹ • z,smul_inv_smul h z⟩
  have trans (x : H) : T h (S.proj (k '' K') x) = S.proj (k '' K) (T h x) := by
    have p := projection_transform action (spinTest h) (T h) (motion h) (hk.measurableSet_image' hK) x
    rw [image_step onto _ (spin_dual h) K] at p
    exact p
  have left : k '' K' ⊆ low E := by rintro _ ⟨z,hz,rfl⟩; exact le' z hz
  have right : k '' K ⊆ low E := by rintro _ ⟨z,hz,rfl⟩; exact le z hz
  have h₁ := axial_transform C a b _ _ (T h) (f v) he (cut _ he)
    (hk.measurableSet_image' hK') (hk.measurableSet_image' hK) left right trans
  rw [← h₁,(T h).norm_map]

variable [AddCommGroup V] [Module ℂ V] {M : PointMultiplet q.physical V τ}

theorem Compose.conditional_read (C : Currents φ) (a : Packet)
    {encode : Hook.S → τ} {T : D1.Vec → D1.Vec → V}
    (raw : PhysicalHook.Primaries M C encode T)
    (B : Boosts S) (action : ∀ x, m.U x = S.U (-x))
    (read : ℝ → V →ₗ[ℂ] D2.Op H)
    {he : 0 < E} (F : D1.RealSmears M q.cut he.le)
    (same : F.read = read E) (test : ∀ n, F.test n = encode (a.probe hookTests n))
    (n : ℕ) :
    Nonempty (D2.Read (jointColumns S C).fst (fun p : Light => nullFreq p.val)
      (conditionalAmp S C) (spectral_split B) s.Ω (family M q.cut read m.tr true n E)) := by
  have hp : S.Coordinates q.physical.P := B.coordinates (generated_by g action)
  have cut := physical_cut g B action he.le
  have agree := canonical_translation g B action
  refine ⟨⟨fun p => readProfile E n p.val,
    momentum_vacuum q.cut he s.Ω (by rw [q.time]; exact s.ground) (fun _ ht => s.fix ht.le),
    momentum_origin q.cut he.le hp cut,?_⟩⟩
  let b := family M q.cut read m.tr true n E
  let y (u w : D2.Dir) := b.M u (b.U w s.Ω)
  let rawColumn := chosenVector S.k (bandColumns S C)
  have value (u w : D2.Dir) :
      ∀ᵐ z ∂η, S.W (y u w) z = readProfile E n (S.k z) •
        (D2.freq (nullFreq (S.k z)) u • D2.amplitude (tangent (rawColumn z)) w) := by
    filter_upwards [momentum_value q.cut he.le hp cut (scalar_link S) u (b.U w s.Ω),
      supported_current (he := he) C a raw B agree (scalar_link S) S.measurable
        read F same test n w] with z h₁ h₂
    refine h₁.trans ?_
    change scalarChart S (b.U w s.Ω) z = _ at h₂
    rw [h₂]
    change D2.freq (nullFreq (S.k z)) u • (if (S.k z).1 ≤ E then
      readProfile E n (S.k z) • D2.amplitude (tangent (rawColumn z)) w else 0) = _
    by_cases h : (S.k z).1 ≤ E
    · rw [if_pos h,smul_comm]
    · simp [h,readProfile]
  intro v w u t c
  let coeff := fun p : Light => shellCoeffs E n v w u t c p.val
  have mc : Measurable coeff := (shell_coeffs_measurable E n v w u t c).comp light_embedding.measurable
  change ENNReal.ofReal (‖S.proj nullPart (y v w + c • y u t)‖^2) = _
  rw [projection_integral S meas_null]
  refine Eq.trans ?_ ((column_integral S C mc).symm.trans ?_)
  · apply lintegral_congr_ae
    rw [map_add,map_smul]
    filter_upwards [ae_restrict_mem (S.measurable meas_null),
      ae_restrict_of_ae (Lp.coeFn_add (S.W (y v w)) (c • S.W (y u t))),
      ae_restrict_of_ae (Lp.coeFn_smul c (S.W (y u t))),
      ae_restrict_of_ae (value v w),ae_restrict_of_ae (value u t)] with z h ha hc hv hu
    have hn : S.k z ∈ nullPart := h
    unfold coeff
    rw [to_light_val hn,shell_response,ha,Pi.add_apply,hc,Pi.smul_apply,hv,hu,smul_comm c,
      ← smul_add,← mul_smul]
  · apply lintegral_congr
    intro p
    unfold coeff
    rw [shell_response,mul_smul c]
    rfl

#print axioms XuGap.Compose.conditional_covariant
#print axioms XuGap.Compose.conditional_read
end XuGap
