import TraceKernel
import LocalBounds.PolynomialGap

/-!
# Projection with the physical conserved stress

Adapted from LocalBounds.PolynomialGap.from_polynomial at the pinned
physical-field input. Only the projected tensor uses the trace-free
choice of representative. The stress in the Ward identity stays fixed.
-/
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace
namespace XuGap
namespace EnergyUnits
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


/-- The spectral representation and the unprojected stress and axial
identifications are used here. There is no assumption of an operator
window, a small-operator estimate or vanishing of a compression. -/
theorem physical_polynomial (W : Type*) [AddCommGroup W] [Module ℂ W]
    (g : Generators m) (φ : Fields m hookTests Λ) (C : Currents φ)
    (q : Charges g φ.grade) (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Packet) (encode : Hook.S → τ)
    (read : ℝ → V →ₗ[ℂ] Op H)
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).trans = m.tr t ∧ (F t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (F t ht).test n = encode (a.probe hookTests n))
    {stressField : D1.Vec → D1.Vec → V}
    (symm : ∀ u v, stressField u v = stressField v u)
    (law : D1.Stress M stressField κ)
    (raw : PhysicalHook.Primaries M C encode stressField)
    (B₀ : Spectral.Boosts Z₀) (agree : ∀ t, 0 < t → m.tr t = B₀.tr t)
    (stress : C.StressLaw) (cons : Hook.Conserved C.T) (cyclic : φ.EnergyCyclic)
    (locality : strong_local φ) (ward : local_variation φ q)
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
  let split := spectral_split B₀
  have comm (E : ℝ) (he : 0 < E) := charge_spectral q B₀ action he.le
  have joint (E : ℝ) (he : 0 < E) := joint_spectral g B₀ action he.le
  have resolution : ∀ᶠ t in lo, Nonempty (D2.Resolution (m.tr t) t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [agree _ ht]
    exact both_meshes B₀ ht
  obtain ⟨rep,p,K,hK,poly⟩ := identified C g a 0 o κ read F (fun t ht => (same t ht).2)
    (by
      intro t ht n i
      rw [test,polarization,← trace_kernel hk symm law o]
      exact PhysicalHook.component raw (a.valid hookTests n) o κ i.1 i.2.1 i.2.2)
  have sm := smears_scale o κ (smear_of_components rep (fun f _ => C.project (improvement o κ) f))
  have dir := derivative_of_components rep g a (fz_derivative M q.cut F same (D1.fzTensor M κ 0) o κ)
  have dual (t : ℝ) (ht : 0 < t) (x : X) : adj ((m.tr t).L x) = (m.tr t).R x := by
    rw [← (same t ht).1]
    exact (F t ht).dual x
  have nesting (t : ℝ) (ht : 0 < t) (x : X) :=
    reduced s.cut m.unitary m.zero m.add m.right dual ht (show t ≤ 4*t by linarith) x
  have both := ground_generators g
  have data := all_blocks M q.cut m.tr read F same
    (Q := fun _ b => Nonempty (D2.Read μ₀ freq amp split s.Ω b)) coneRead
  refine combine_tests M q.cut m.tr read F same κ split.T s.Ω fun timeSmall => ?_
  refine from_displacement (W := W) (ex := s.external) (π := g.π)
    (R := (polyNet φ q cyclic locality ward).probes 0)
    (Loc := fun r => D3.EvenLocal ((polyNet φ q cyclic locality ward).probes 0 r))
    M q.cut s.Ω 0 read m.tr (D12.Canonical.family M q.cut read m.tr) o hk F same
    (fun t ht n => zero_test M ((F t ht).test n)) (block_laws M q.cut m.tr read F same κ)
    ν cov frame (momentum_sectors q comm) resolution joint data timeSmall
    (fun t ht x => (nesting t ht x).1) (fun t ht x => (nesting t ht x).2)
    (charge_energy q) s.dense both.1 both.2 cons rfl rfl sm (insert_of_components rep a)
    ?_ dir poly (restrict_of_components rep a) D3.measurementCost_nonneg
    (poly_measure φ q cyclic locality ward) (fun _ _ => Iff.rfl) axis_unit ?_ φ.word ?_
    (fun _ hd => φ.cyclic_right cyclic hd.le) ?_ ?_ ?_ Z₀.μ ?_ B₀.future B₀.longitudinal
  · intro i
    exact (Currents.obs_ordinary g stress (improvement o κ) a i).mono
      fun _ h => ordinary_scale (D1.sign o) h
  · intro i
    let D := D1.values M (D1.fzTensor M κ 0) read o κ i
    have real (t : ℝ) (ht : 0 < t) : adj (D t) = D t := by
      let sm := D1.generated (F t ht) 0 κ (fun n => zero_test M ((F t ht).test n))
      unfold D D1.values
      rw [← (same t ht).2]
      exact D1.hermitian (D1.from_smears sm) o κ i.1 i.2.1 i.2.2
    obtain ⟨hS,hV,hw,hm,member,scaled⟩ :=
      realized_column g C q B₀ agree a _ i (rep i) hK (poly i) real
    have h := poly_graph φ q cyclic locality ward (by norm_num : 0 < (3:ℝ))
      (complexField (C.Z (improvement o κ) i)) member
    exact ⟨_,_,3,_,_,by norm_num,hS,hV,hw,hm,h.1,h.2,scaled⟩
  · intro w
    obtain ⟨r,hr⟩ := Currents.word_ordinary g stress w
    exact ⟨r,ordinary_scale (D1.sign o) hr⟩
  · intro d hd
    rw [g.time]
    exact s.vac hd.le
  · intro d hd w
    rw [g.time]
    exact s.ham hd.le (φ.word w)
  · intro v hv
    rw [q.time] at hv
    exact s.unique v hv
  · intro d hd v
    rw [physical_energy g B₀ action hd]
    exact Z₀.spectral d v

#print axioms XuGap.EnergyUnits.physical_polynomial
end EnergyUnits
end XuGap
