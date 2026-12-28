import LocalBounds.ProjectionLocal
import LocalBounds.Scaled
import LocalBounds.PhysicalHook

/-!
# From one spectral representation and primary smears to the gap conclusion

There is just one set of finite translations, one graded Hilbert space
and one point multiplet. The two operator-valued tests, the axis,
the support cone, the physical window, the scales and the closed local
graphs are derived. The null-cone spectral read and both finite
displacement estimates remain genuine inputs.
-/
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace
namespace XuGap
open Hook Compose
open Continuum (Fields Sector Motion Generators Charges Currents Ops hookTests Packet)

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000

local notation "Test" => SchwartzMap Momentum ℂ
local notation "adj" => ContinuousLinearMap.adjoint
local notation "lo" => 𝓝[>] (0 : ℝ)

variable {H V W Λ τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}
    {φ : Fields m hookTests Λ} {q : Charges g φ.grade}
    {Z G B : Type*} [MeasurableSpace Z] [Group G] [MeasurableSpace G]
    [MulAction G Z] [MeasurableSMul₂ G Z] [MeasurableMul G]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {μ₀ : Measure Z} [SigmaFinite μ₀] {L : G → D2.V ≃L[ℝ] D2.V}
    {amp : Z → D2.V →L[ℝ] B} {freq : Z → D2.V →ₗ[ℝ] ℝ}
    {X₀ : Type*} [MeasurableSpace X₀] {η : Measure X₀} {Z₀ : Spectral.Model H η}


theorem Compose.realized_column (g : Generators m) (C : Currents φ) (q : Charges g φ.grade)
    (B₀ : Spectral.Boosts Z₀) (agree : ∀ t, 0 < t → m.tr t = B₀.tr t)
    (a : Packet) (c : ℝ) (i : Index) {D : ℝ → Op H}
    (rep : Continuum.Represents m hookTests (C.Z c i) D)
    {p : ℕ} {K : ℝ} (hK : 0 ≤ K) (poly : ∀ t, 0 < t → ‖D t‖ ≤ K * (1+t)^p)
    (real : ∀ t, 0 < t → adj (D t) = D t) :
    let Y := fullColumn B₀ hK poly
    let T := complexField (C.Z c i)
    D6.Column D s.Ω Y ∧ D6.Column (fun x => adj (D x)) s.Ω Y ∧
      PhysicalWindow s.P D Y ∧ MomentumColumn axis Y ∧
      (∀ r, 0 < r → ∀ f : Test, tsupport (⇑f) ⊆ Metric.ball 0 r →
        local_smear φ (diamond 0 (3*r)) (T f)) ∧
      ScaledRead q.cut s.Ω Y Y (fun f => (T f).act) (fun f => (T f).dagger.act) := by
  have action := full_action B₀ agree
  have cut (t : ℝ) (ht : 0 < t) := physical_cut g B₀ action ht.le
  have nest (u b : ℝ) (hu : 0 < u) (hub : u ≤ b) :
      D u = Z₀.P u * D b * Z₀.P u := by
    rw [← cut u hu]
    exact rep.restrict a hu hub
  have fixed (x : Spacetime) : Z₀.U x s.Ω = (s.Ω : H) := by
    have h := ground_fixed g (-x)
    rwa [action,neg_neg] at h
  obtain ⟨l,r⟩ := both_columns B₀ hK poly fixed real
  refine ⟨l,r,?_,unbounded_support B₀ nest hK poly,fun _ hr f => complex_local C q c i hr f,
    scaled_read B₀ agree cut rep nest hK poly q.cut⟩
  filter_upwards [self_mem_nhdsWithin,double_window B₀ nest hK poly] with t (ht : 0 < t) h
  rw [cut _ ht]
  exact h

/-- The spectral representation and the unprojected stress and axial
identifications are used here. There is no assumption of an operator
window, a small-operator estimate or vanishing of a compression. -/
theorem Compose.from_charts (W : Type*) [AddCommGroup W] [Module ℂ W]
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
    (locality : strong_local φ) (ward : super_local φ q)
    (ν : Measure G) [SFinite ν] [NeZero ν] [ν.IsMulRightInvariant]
    (cov : D2.Covariant μ₀ L amp) (frame : ∀ z, D2.NullFrame L z (freq z))
    (coneRead : ∀ᶠ t in lo, ∀ n, Nonempty (D2.Read μ₀ freq amp (spectral_split B₀) s.Ω
      (D12.Canonical.family M q.cut read m.tr true n t)))
    :
    from_tests W M m.tr read (spectral_split B₀).T s.Ω
      (∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M (D1.fzTensor M κ 0) read o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport Z₀.μ, z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  have action := full_action B₀ agree
  have phys (f : Hook.S) (hf : HasCompactSupport f.val) (i : Index) :
      D1.tested M (encode f) (polarization M 0 o κ i) =
        (Hook.field C.T C.J (improvement o κ) (Currents.single i f)).act :=
    PhysicalHook.component raw hf o κ i.1 i.2.1 i.2.2
  refine on_sector W g φ C q M o hk a encode read F same test phys stress cons cyclic locality ward
    ν cov frame (fun _ he => charge_spectral q B₀ action he.le) ?_
    (fun _ he => joint_spectral g B₀ action he.le) coneRead axis_unit ?_ Z₀.μ ?_ B₀.future B₀.longitudinal
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [agree _ ht]
    exact both_meshes B₀ ht
  · intro Ds i
    obtain ⟨rep,p,K,hK,poly⟩ := identified C g a 0 o κ read F (fun t ht => (same t ht).2)
      (PhysicalHook.probes a 0 o κ raw F test)
    let D := D1.values M (D1.fzTensor M κ 0) read o κ i
    have real (t : ℝ) (ht : 0 < t) : adj (D t) = D t := by
      let sm := D1.generated (F t ht) 0 κ (fun n => zero_test M ((F t ht).test n))
      unfold D D1.values
      rw [← (same t ht).2]
      exact D1.hermitian (D1.from_smears sm) o κ i.1 i.2.1 i.2.2
    exact ⟨_,_,3,complexField (C.Z (improvement o κ) i),by norm_num,
      realized_column g C q B₀ agree a _ i (rep i) hK (poly i) real⟩
  · intro d hd v
    rw [physical_energy g B₀ action hd]
    exact Z₀.spectral d v

#print axioms XuGap.Compose.realized_column
#print axioms XuGap.Compose.from_charts
end XuGap
