import LocalBounds.TensorGap

/-!
# Physical stress with arbitrary metric term

Specialize the translation chart and polynomial net argument of
LocalBounds.A2Gap, JointChart and PolynomialGap to the projected
hook identity. Only the projected identity uses the representative with χ = 0.
Conservation, smearing and the graph-local net use the given currents.
-/
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace
namespace XuGap
open Compose Hook
open Continuum (Fields Sector Motion Generators Charges Currents Ops hookTests Packet)

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000


attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] spinAct spin_measurable_action joint_columns_finite

variable {H V Λ τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}
    {φ : Fields m hookTests Λ} {q : Charges g φ.grade}


local notation "adj" => ContinuousLinearMap.adjoint
local notation "lo" => 𝓝[>] (0 : ℝ)

theorem EnergyUnits.from_physical_trace (W : Type*) [AddCommGroup W] [Module ℂ W]
    (g : Generators m) (φ : Fields m hookTests Λ) (C : Currents φ)
    (q : Charges g φ.grade) (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Packet) (encode : Hook.S → τ)
    (read : ℝ → V →ₗ[ℂ] Op H)
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).trans = m.tr t ∧ (F t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (F t ht).test n = encode (a.probe hookTests n))
    {χ : V} (raw : PhysicalHook.Primaries M C encode (D1.fzTensor M κ χ))
    (stress : C.StressLaw) (cons : Hook.Conserved C.T) (cyclic : φ.EnergyCyclic)
    (locality : strong_local φ) (ward : local_variation φ q)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (field : ∀ h f, HasCompactSupport (Hook.S.val f) → ∀ i,
      T h (axialTest C f (spinTest h (Hook.e i))) =
        axialTest C (spinTestFunction h f) (Hook.e i)) :
    from_tests W M m.tr read (physicalProj m Spectral.timelike) s.Ω
      (∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M (D1.fzTensor M κ χ) read o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport (physicalMeasure m), z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  have values : D1.values M (D1.fzTensor M κ χ) read o κ =
      D1.values M (D1.fzTensor M κ 0) read o κ := by
    unfold D1.values
    rw [D1.trace_independent M o κ χ]
  rw [values]
  obtain ⟨X₀,ms,η,Z₀,action⟩ := charged_model q
  rw [physical_projection action Spectral.meas_timelike,physical_measure action]
  let B₀ := spinBoosts action T unit mul strong motion
  have agree := canonical_translation g B₀ action
  have cov := conditional_covariant g C B₀ action T motion (spin_axial_probe C a T field)
  obtain ⟨ν,hν,hne,hr⟩ := spinHaar
  let split := spectral_split B₀
  have coneRead : ∀ᶠ t in lo, ∀ n, Nonempty (D2.Read (jointColumns Z₀ C).fst
      (fun p : Light => nullFreq p.val) (conditionalAmp Z₀ C) split s.Ω
      (D12.Canonical.family M q.cut read m.tr true n t)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact fun n => conditional_read (he := ht) C a raw B₀ action read
      (F t ht) (same t ht).2 (test t ht) n
  have probes := PhysicalHook.probes a χ o κ raw F test
  unfold Compose.polarization at probes
  rw [D1.trace_independent M o κ χ] at probes
  have comm (E : ℝ) (he : 0 < E) := charge_spectral q B₀ action he.le
  have joint (E : ℝ) (he : 0 < E) := joint_spectral g B₀ action he.le
  have resolution : ∀ᶠ t in lo, Nonempty (D2.Resolution (m.tr t) t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [agree _ ht]
    exact both_meshes B₀ ht
  obtain ⟨rep,p,K,hK,poly⟩ := identified C g a 0 o κ read F (fun t ht => (same t ht).2)
    probes
  have sm := smears_scale o κ (smear_of_components rep (fun f _ => C.project (improvement o κ) f))
  have dir := derivative_of_components rep g a (fz_derivative M q.cut F same (D1.fzTensor M κ 0) o κ)
  have dual (t : ℝ) (ht : 0 < t) (x : X) : adj ((m.tr t).L x) = (m.tr t).R x := by
    rw [← (same t ht).1]
    exact (F t ht).dual x
  have nesting (t : ℝ) (ht : 0 < t) (x : X) :=
    reduced s.cut m.unitary m.zero m.add m.right dual ht (show t ≤ 4*t by linarith) x
  have both := ground_generators g
  have data := all_blocks M q.cut m.tr read F same
    (Q := fun _ b => Nonempty (D2.Read (jointColumns Z₀ C).fst (fun p : Light => nullFreq p.val)
      (conditionalAmp Z₀ C) split s.Ω b)) coneRead
  refine combine_tests M q.cut m.tr read F same κ split.T s.Ω fun timeSmall => ?_
  refine from_displacement (W := W) (ex := s.external) (π := g.π)
    (R := (polyNet φ q cyclic locality ward).probes 0)
    (Loc := fun r => D3.EvenLocal ((polyNet φ q cyclic locality ward).probes 0 r))
    M q.cut s.Ω 0 read m.tr (D12.Canonical.family M q.cut read m.tr) o hk F same
    (fun t ht n => zero_test M ((F t ht).test n)) (block_laws M q.cut m.tr read F same κ)
    ν cov (freq := fun p : Light => nullFreq p.val) (fun p => Classical.choice (spin_frames p))
    (momentum_sectors q comm) resolution joint data timeSmall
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

#print axioms XuGap.EnergyUnits.from_physical_trace
end XuGap
