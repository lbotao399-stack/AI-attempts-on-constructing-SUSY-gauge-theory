import LocalBounds.Covariant
import LocalBounds.PolynomialGap

/-!
# Conditional mass gap from real smears, spectra and the two displacements

All top-level premises are explicit. One Hilbert space, common domain,
current multiplet and pair of translation actions are used throughout.
Neither a Ward conclusion nor a filtered null-cone read is a premise.

The first theorem specifies the finite tests before either witness is
chosen. The second version uses fixed witnesses on all admissible tests
and returns the physical gap directly. Neither proves the separated
product estimates required to meet the request for those tests.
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


variable {H V Λ τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}
    {φ : Fields m hookTests Λ} {q : Charges g φ.grade}
    {Z G B : Type*} [MeasurableSpace Z] [Group G] [MeasurableSpace G]
    [MulAction G Z] [MeasurableSMul₂ G Z] [MeasurableMul G]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {μ₀ : Measure Z} [SigmaFinite μ₀] {L : G → D2.V ≃L[ℝ] D2.V}
    {X₀ : Type*} [MeasurableSpace X₀] {η : Measure X₀} {Z₀ : Spectral.Model H η}


theorem Compose.from_fields (W : Type*) [AddCommGroup W] [Module ℂ W]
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
    (ν : Measure G) [SFinite ν] [NeZero ν] [ν.IsMulRightInvariant]
    (k : Z → Spectral.Four) (embed : MeasurableEmbedding k)
    (null : ∀ z, k z ∈ Spectral.nullPart)
    (I : H →L[ℂ] Lp B 2 μ₀) (link : intertwines Z₀ I k)
    (norm : ∀ x, ‖I x‖ = ‖Z₀.proj Spectral.nullPart x‖)
    (comp : ∀ h n v, L (h * n) v = L n (L h v))
    (meas : ∀ v, Measurable (fun h => L h v))
    (dual : ∀ h z v, nullFreq (k (h • z)) v = nullFreq (k z) (L h v))
    (T : G → H ≃ₗᵢ[ℂ] H) (motion : ∀ h x v, m.U x (T h v) = T h (m.U (L h x) v))
    (field : ∀ h, ∃ b c : Packet, ∀ v n,
      T h (axialTest C (b.probe hookTests n) (L h v)) = axialTest C (c.probe hookTests n) v)
    (p₀ : Z) (transitive : ∀ z, ∃ h : G, h • p₀ = z)
    (base : D2.NullFrame L p₀ (nullFreq (k p₀))) :
    from_tests W M m.tr read (spectral_split B₀).T s.Ω
      (∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M (D1.fzTensor M κ 0) read o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport Z₀.μ, z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  have cov := axial_covariant g C B₀ agree link embed null norm comp meas dual T motion field
  have frame (p : Z) : Nonempty (D2.NullFrame L p (nullFreq (k p))) :=
    D2.frames_from_one (k := nullFreq ∘ k) p₀ transitive comp (fun h => dual h p₀) base p
  refine from_polynomial W g φ C q M o hk a encode read F same test raw B₀ agree
    stress cons cyclic locality ward ν cov
    (freq := nullFreq ∘ k) (fun z => Classical.choice (frame z)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact fun n => cone_read (he := ht) C a raw B₀ agree link embed.measurable norm read
    (F t ht) (same t ht).2 (test t ht) n

theorem Compose.gap_of_fields (W : Type*) [AddCommGroup W] [Module ℂ W]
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
    (ν : Measure G) [SFinite ν] [NeZero ν] [ν.IsMulRightInvariant]
    (k : Z → Spectral.Four) (embed : MeasurableEmbedding k)
    (null : ∀ z, k z ∈ Spectral.nullPart)
    (I : H →L[ℂ] Lp B 2 μ₀) (link : intertwines Z₀ I k)
    (norm : ∀ x, ‖I x‖ = ‖Z₀.proj Spectral.nullPart x‖)
    (comp : ∀ h n v, L (h * n) v = L n (L h v))
    (meas : ∀ v, Measurable (fun h => L h v))
    (dual : ∀ h z v, nullFreq (k (h • z)) v = nullFreq (k z) (L h v))
    (T : G → H ≃ₗᵢ[ℂ] H) (motion : ∀ h x v, m.U x (T h v) = T h (m.U (L h x) v))
    (field : ∀ h, ∃ b c : Packet, ∀ v n,
      T h (axialTest C (b.probe hookTests n) (L h v)) = axialTest C (c.probe hookTests n) v)
    (p₀ : Z) (transitive : ∀ z, ∃ h : G, h • p₀ = z)
    (base : D2.NullFrame L p₀ (nullFreq (k p₀)))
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
    from_fields W g φ C q M o hk a encode read F same test raw B₀ agree
      stress cons cyclic locality ward ν k embed null I link norm comp meas dual T motion field
      p₀ transitive base
  exact finish Z₁ v Y hv (fun p _ => ordinary A aA p) (fun p _ => strict K aK p)

#print axioms XuGap.Compose.from_fields
#print axioms XuGap.Compose.gap_of_fields
end XuGap
