import LocalBounds.SpinGap
import LocalBounds.SpinBoost
import LocalBounds.CanonicalTranslation
import LocalBounds.SpinSmears

/-!
# Positive-band motion, boosts and packet covariance from the same data

The representation of the spin cover acts on the actual Hilbert space.
Its strong continuity is required here. The joint chart reads the full
physical translations with the sign convention already used in XuGap.
Only four vacuum identities for each ordinary real test are needed.
-/
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace
namespace XuGap
open Compose UniformGradient
open Continuum (Fields Sector Motion Generators Charges Currents Ops hookTests Packet)

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000


attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] spinAct spin_measurable_action

variable {H V Λ τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}
    {φ : Fields m hookTests Λ} {q : Charges g φ.grade}
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {μ₀ : Measure Light} [SigmaFinite μ₀]
    {X₀ : Type*} [MeasurableSpace X₀] {η : Measure X₀} {Z₀ : Spectral.Model H η}


theorem Compose.chart_translation (Z : Spectral.Chart H η)
    (law : ∀ x v, ∀ᵐ y ∂η, Z.W (m.U x v) y =
      Spectral.phase (Spectral.split (-x)) (Z.k y) * Z.W v y) :
    ∀ x, m.U x = Z.model.U (-x) := by
  intro x
  apply ContinuousLinearMap.ext
  intro v
  apply Z.W.injective
  apply Lp.ext
  filter_upwards [law x v,Z.translations (Spectral.split (-x)) v] with y h h'
  exact h.trans h'.symm

theorem Compose.from_motion (W : Type*) [AddCommGroup W] [Module ℂ W]
    (g : Generators m) (φ : Fields m hookTests Λ) (C : Currents φ)
    (q : Charges g φ.grade) (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Packet) (encode : Hook.S → τ)
    (read : ℝ → V →ₗ[ℂ] Op H)
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).trans = m.tr t ∧ (F t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (F t ht).test n = encode (a.probe hookTests n))
    (raw : PhysicalHook.Primaries M C encode (D1.fzTensor M κ 0))
    (action : ∀ x, m.U x = Z₀.U (-x))
    (stress : C.StressLaw) (cons : Hook.Conserved C.T) (cyclic : φ.EnergyCyclic)
    (locality : strong_local φ) (ward : local_variation φ q)
    (I : H →L[ℂ] Lp B 2 μ₀) (link : intertwines Z₀ I (fun z : Light => z.val))
    (norm : ∀ x, ‖I x‖ = ‖Z₀.proj Spectral.nullPart x‖)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (field : ∀ h f, HasCompactSupport (Hook.S.val f) → ∀ i,
      T h (axialTest C f (spinTest h (Hook.e i))) =
        axialTest C (spinTestFunction h f) (Hook.e i)) :
    from_tests W M m.tr read (Z₀.proj Spectral.timelike) s.Ω
      (∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M (D1.fzTensor M κ 0) read o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport Z₀.μ, z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  let B₀ := spinBoosts action T unit mul strong motion
  exact from_spin W g φ C q M o hk a encode read F same test raw B₀
    (canonical_translation g B₀ action) stress cons cyclic locality ward I link norm T motion
    (spin_axial_probe C a T field)

theorem Compose.gap_of_motion (W : Type*) [AddCommGroup W] [Module ℂ W]
    (g : Generators m) (φ : Fields m hookTests Λ) (C : Currents φ)
    (q : Charges g φ.grade) (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Packet) (encode : Hook.S → τ)
    (read : ℝ → V →ₗ[ℂ] Op H)
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).trans = m.tr t ∧ (F t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (F t ht).test n = encode (a.probe hookTests n))
    (raw : PhysicalHook.Primaries M C encode (D1.fzTensor M κ 0))
    (action : ∀ x, m.U x = Z₀.U (-x))
    (stress : C.StressLaw) (cons : Hook.Conserved C.T) (cyclic : φ.EnergyCyclic)
    (locality : strong_local φ) (ward : local_variation φ q)
    (I : H →L[ℂ] Lp B 2 μ₀) (link : intertwines Z₀ I (fun z : Light => z.val))
    (norm : ∀ x, ‖I x‖ = ‖Z₀.proj Spectral.nullPart x‖)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (field : ∀ h f, HasCompactSupport (Hook.S.val f) → ∀ i,
      T h (axialTest C f (spinTest h (Hook.e i))) =
        axialTest C (spinTestFunction h f) (Hook.e i))
    (Z₁ : Orbit W (Op H)) (v : ℂ) (Y : Momentum → ℝ → ℝ → UniformGradient.Z →ₗ[ℂ] W)
    (hv : v ≠ 0)
    (ordinary : ∀ A, Covered A → ∀ p : Probe A,
      Displacement M (blocks m.tr (positive read)) Z₁ v Y p)
    (strict : ∀ A, Covered A → ∀ p : Probe A,
      StrictDisplacement M
        (post (pair (Z₀.proj Spectral.timelike) (s.Ω:H)) (blocks m.tr (positive read)))
        (post (pair (Z₀.proj Spectral.timelike) (s.Ω:H)) Z₁) v Y p) :
    ∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M (D1.fzTensor M κ 0) read o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport Z₀.μ, z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2 := by
  obtain ⟨A,aA,tests,K,aK,reverse,finish⟩ :=
    from_motion W g φ C q M o hk a encode read F same test raw action
      stress cons cyclic locality ward I link norm T unit mul strong motion field
  exact finish Z₁ v Y hv (fun p _ => ordinary A aA p) (fun p _ => strict K aK p)

#print axioms XuGap.Compose.chart_translation
#print axioms XuGap.Compose.from_motion
#print axioms XuGap.Compose.gap_of_motion
end XuGap
