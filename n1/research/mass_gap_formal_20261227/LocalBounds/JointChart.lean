import LocalBounds.Conditional

/-!
# A single joint translation chart suffices for the null sector

The axial data use the given scalar chart of the full physical Hilbert
space, with arbitrary spectral multiplicity. The measure on the punctured
cone and the four Hilbert-valued amplitudes are constructed internally.
No second chart or projection intertwiner occurs in these statements.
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
attribute [local instance] spinAct spin_measurable_action joint_columns_finite

variable {H V Λ τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}
    {φ : Fields m hookTests Λ} {q : Charges g φ.grade}
    {X₀ : Type*} [MeasurableSpace X₀] {η : Measure X₀} {Z₀ : Spectral.Model H η}


theorem Compose.from_joint_chart (W : Type*) [AddCommGroup W] [Module ℂ W]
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
  have agree := canonical_translation g B₀ action
  have cov := conditional_covariant g C B₀ action T motion (spin_axial_probe C a T field)
  obtain ⟨ν,hν,hne,hr⟩ := spinHaar
  refine from_polynomial W g φ C q M o hk a encode read F same test raw B₀ agree
    stress cons cyclic locality ward ν cov (freq := fun p : Light => nullFreq p.val)
    (fun p => Classical.choice (spin_frames p)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact fun n => conditional_read (he := ht) C a raw B₀ action read
    (F t ht) (same t ht).2 (test t ht) n

theorem Compose.gap_of_joint_chart (W : Type*) [AddCommGroup W] [Module ℂ W]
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
    from_joint_chart W g φ C q M o hk a encode read F same test raw action
      stress cons cyclic locality ward T unit mul strong motion field
  exact finish Z₁ v Y hv (fun p _ => ordinary A aA p) (fun p _ => strict K aK p)

#print axioms XuGap.Compose.from_joint_chart
#print axioms XuGap.Compose.gap_of_joint_chart
end XuGap
