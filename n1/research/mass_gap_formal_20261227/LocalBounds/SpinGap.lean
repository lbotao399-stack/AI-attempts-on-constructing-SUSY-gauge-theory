import LocalBounds.Master
import LocalBounds.SpinFrame

/-!
# Conditional gap with the concrete spin cover

The entire punctured future cone is used as the null spectral base.
No choice of a measurable group, right invariant measure, spectral orbit,
null frame, stabilizer or action on test directions is required from the
field theory. The null-sector embedding may have arbitrary multiplicity.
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


theorem Compose.from_spin (W : Type*) [AddCommGroup W] [Module ℂ W]
    (g : Generators m) (φ : Fields m hookTests Λ) (C : Currents φ)
    (q : Charges g φ.grade) (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Packet) (encode : Hook.S → τ)
    (read : ℝ → V →ₗ[ℂ] Op H)
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).trans = m.tr t ∧ (F t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (F t ht).test n = encode (a.probe hookTests n))
    (raw : PhysicalHook.Primaries M C encode (D1.fzTensor M κ 0))
    (B₀ : Spectral.Boosts Z₀) (agree : ∀ t, 0 < t → m.tr t = B₀.tr t)
    (stress : C.StressLaw) (cons : Hook.Conserved C.T) (cyclic : φ.EnergyCyclic)
    (locality : strong_local φ) (ward : local_variation φ q)
    (I : H →L[ℂ] Lp B 2 μ₀) (link : intertwines Z₀ I (fun z : Light => z.val))
    (norm : ∀ x, ‖I x‖ = ‖Z₀.proj Spectral.nullPart x‖)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (field : ∀ h, ∃ b c : Packet, ∀ v n,
      T h (axialTest C (b.probe hookTests n) (spinTest h v)) = axialTest C (c.probe hookTests n) v) :
    from_tests W M m.tr read (spectral_split B₀).T s.Ω
      (∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M (D1.fzTensor M κ 0) read o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport Z₀.μ, z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  obtain ⟨ν,hν,hne,hr⟩ := spinHaar
  exact from_fields W g φ C q M o hk a encode read F same test raw B₀ agree
    stress cons cyclic locality ward ν (fun z : Light => z.val) light_embedding
    (fun z => z.property) I link norm spin_test_mul measurable_spin_test spin_dual T motion field
    pole spin_transitive spinFrame

theorem Compose.gap_of_spin (W : Type*) [AddCommGroup W] [Module ℂ W]
    (g : Generators m) (φ : Fields m hookTests Λ) (C : Currents φ)
    (q : Charges g φ.grade) (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Packet) (encode : Hook.S → τ)
    (read : ℝ → V →ₗ[ℂ] Op H)
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).trans = m.tr t ∧ (F t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (F t ht).test n = encode (a.probe hookTests n))
    (raw : PhysicalHook.Primaries M C encode (D1.fzTensor M κ 0))
    (B₀ : Spectral.Boosts Z₀) (agree : ∀ t, 0 < t → m.tr t = B₀.tr t)
    (stress : C.StressLaw) (cons : Hook.Conserved C.T) (cyclic : φ.EnergyCyclic)
    (locality : strong_local φ) (ward : local_variation φ q)
    (I : H →L[ℂ] Lp B 2 μ₀) (link : intertwines Z₀ I (fun z : Light => z.val))
    (norm : ∀ x, ‖I x‖ = ‖Z₀.proj Spectral.nullPart x‖)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (field : ∀ h, ∃ b c : Packet, ∀ v n,
      T h (axialTest C (b.probe hookTests n) (spinTest h v)) = axialTest C (c.probe hookTests n) v)
    (Z₁ : Orbit W (Op H)) (v : ℂ) (Y : Momentum → ℝ → ℝ → UniformGradient.Z →ₗ[ℂ] W)
    (hv : v ≠ 0)
    (ordinary : ∀ A, Covered A → ∀ p : Probe A,
      Displacement M (blocks m.tr (positive read)) Z₁ v Y p)
    (strict : ∀ A, Covered A → ∀ p : Probe A,
      StrictDisplacement M
        (post (pair (spectral_split B₀).T (s.Ω:H)) (blocks m.tr (positive read)))
        (post (pair (spectral_split B₀).T (s.Ω:H)) Z₁) v Y p) :
    ∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M (D1.fzTensor M κ 0) read o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport Z₀.μ, z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2 := by
  obtain ⟨A,aA,tests,K,aK,reverse,finish⟩ :=
    from_spin W g φ C q M o hk a encode read F same test raw B₀ agree
      stress cons cyclic locality ward I link norm T motion field
  exact finish Z₁ v Y hv (fun p _ => ordinary A aA p) (fun p _ => strict K aK p)

#print axioms XuGap.Compose.from_spin
#print axioms XuGap.Compose.gap_of_spin
end XuGap
