import LocalBounds.FramePower
import LocalBounds.MeasuredGap
/-! Feed the projected trace to the physical spectrum reduction.
Recover powers for the same compact smears and leave only the two
finite compact-site queries, with no Wilson model imposed here. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
variable {n : Spatial} {j : ℝ} {p : Bool}


attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
attribute [local instance] spinAct spin_measurable_action joint_columns_finite

theorem Compose.laboratory_metric (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (C : Currents (F.build g q.positive hookTests loc))
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (sample : sampleLabels M encode label)
    {χ : V} (raw : PhysicalHook.Primaries M C encode (D1.fzTensor M κ χ))
    (stress : C.StressLaw) (cons : Hook.Conserved C.T)
    (cyclic : (F.build g q.positive hookTests loc).HilbertCyclic)
    (variations : rawVariations F q)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (law : dottedLaw q T)
    (vector : smearCovariant T M encode (vectorCurrent M) (fun h w => spinTest h w))
    (hX : smearCovariant T M encode (fun _ : Unit => M.X) (fun _ i => i))
    (hB : smearCovariant T M encode (fun z => B (fourDotted z)) pullSpinor)
    (tensor : primitiveTensor M R encode B) (vacuum : scalarVacuum M encode v)
    (l : Z → Momentum → Fin 4 → Λ)
    (frames : ∀ z w, orthogonalFrame z w → ∀ hz : det z (perp z) = 1,
      compactFields M R encode v (l z w) hz w)
    (par : ∀ z w, F.parity (l z w 3) = false ∧ F.parity (l z w 0) = false ∧
      F.parity (l z w 1) = true ∧ F.parity (l z w 2) = true) :
    (∀ {L : Finset UniformGradient.Chart} (p : Probe L),
      siteWeights T F p (l p.spinor p.w) ∧ sitePowers F (l p.spinor p.w)) ∧
    from_compact (F:=F) M encode (physicalProj m Spectral.timelike)
      (∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M (D1.fzTensor M κ χ)
        (readFromTests (samples_physical loc sample)) o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport (physicalMeasure m), z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  let entries := samples_physical loc sample
  let φ := F.build g q.positive hookTests loc
  let a := Packet.standard
  let read := readFromTests entries
  let G := realFromTests entries raw a
  have same : ∀ e, ∀ he : 0 < e, (G e he).trans = m.tr e ∧ (G e he).read = read e :=
    fun _ _ => ⟨rfl,rfl⟩
  have test : ∀ e, ∀ he : 0 < e, ∀ n, (G e he).test n = encode (a.probe hookTests n) :=
    fun _ _ _ => rfl
  have cov := current_covariance (F:=F) (q:=q) loc C a G same test raw vector
  have core := φ.energy_cyclic g q.positive cyclic
  have locality := φ.strong_local (F.graphs g q.positive hookTests loc)
  have ward := compact_ward (F:=F) (q:=q) loc variations
  refine ⟨fun p => frame_power reg loc cyclic sample a G same test T unit mul strong motion
    variations law cov hX hB tensor vacuum l frames par p,?_⟩
  rw [(StressTrace.projected M (readFromTests (samples_physical loc sample)) o κ χ).1]
  have commute := (physical_spectrum q T unit mul strong motion).2.2.2.2.2.2.2
    _ Spectral.meas_timelike
  have bound := ((physical_pvm g q.positive).2.2.2.1 _ Spectral.meas_timelike).2.1
  refine need_compact loc a G (fun t ht => (same t ht).2) test ?_
  refine need_sites (Op H) M (physical_pieces s) bound (fun e he => (commute e he).1)
    (fun e he => (commute e he).2) ?_
  refine from_metric_translations (Op H) g φ C q M o hk a encode read G same test raw
    stress cons core locality ward T unit mul strong motion ?_
  intro h f hf i
  exact axial_covariance g C a G same test raw T unit mul strong motion cov h f hf _

#print axioms XuGap.Compose.laboratory_metric
end XuGap
