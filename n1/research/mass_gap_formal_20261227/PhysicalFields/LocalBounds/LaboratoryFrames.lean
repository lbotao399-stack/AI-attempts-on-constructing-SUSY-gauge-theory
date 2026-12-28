import LocalBounds.LaboratoryFinish
import LocalBounds.LaboratoryMetric
import LocalBounds.ObservableGap
/-! The compact-test quotient only supplies the spin and
charge identities for the finite probes. The short-distance
data are measured with the original, unquotiented fields. -/
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace
namespace XuGap
open Compose UniformGradient
open Continuum (PointFamily Fields Sector Motion Generators Charges Currents Ops hookTests Packet)

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
attribute [local instance] spinAct spin_measurable_action joint_columns_finite

variable {H : Type} {V τ : Type} {Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}

theorem Compose.gap_from_laboratory_frames (g : Generators m) (G : PointFamily m Λ) (reg : regularOnCore G)
    (q : Charges g G.grade)
    (loc : G.Local g q.positive hookTests) (C : Currents (G.build g q.positive hookTests loc))
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (encode : Hook.S → τ)
    (label : Bool → V → Λ) (h : sampleLabels (F:=G) M encode label)
    (a one : V) (ha : scalarSample M encode a) (ho : unitSample M encode one)
    (block : ∀ f ∈ Hook.compactTests, ∀ i j,
      D1.tested M (encode f) (D1.cart2 (D1.fzTensor M κ 0) i j) =
        StressTrace.mixed (fun a b => (C.T a b f).act) i j)
    (axial : ∀ f ∈ Hook.compactTests, ∀ j,
      D1.tested M (encode f) (D1.cart (D1.J M) j) = Hook.sg j • (C.J j f).act)
    (stress : weakStress C g)
    (cyclic : (G.build g q.positive hookTests loc).HilbertCyclic)
    (variations : smearVariations G q)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (turn : ∀ k : SU2, smearTurns G q k.val (T k.val)) (law : dottedLaw q T)
    (U₀ : SL2 →* (V ≃ₗ[ℂ] V)) (cov : slotCovariant T M encode U₀)
    (scalar : ∀ r, U₀ r M.X = M.X)
    (vector : ∀ r i j, U₀ r (M.J i j) =
      D1.mix (matrixColumn r i) (D1.jz M (bar (matrixColumn r j))))
    (v : ℂ) (pos : v ≠ 0)
    (hv : (G.point (label false a)).form s.Ω s.Ω = v)
    (B₀ : BoostCover.Tensor 4 0 →ₗ[ℂ] V)
    (base : B₀ (fourDotted (1,0)) = M.Bstar)
    (quartic : ∀ r z, U₀ r (B₀ (fourDotted z)) = B₀ (fourDotted (dottedImage r z)))
    (stat : slotStatistics M encode U₀)
    (lines : laboratoryLines (F:=G) (q:=q) M U₀ label a one v (readFromTests (samples_physical loc h))) :
    ∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M
          (D1.fzTensor M κ (StressTrace.shift (D1.fzTensor M κ 0))) (readFromTests (samples_physical loc h)) o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport (physicalMeasure m), z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2 := by
  let M' := compactMultiplet M encode
  have hs := quotient_samples (F:=G) (q:=q) h
  have e := samples_physical (F:=G) (q:=q) loc h
  have e' := samples_physical (F:=G) (q:=q) loc hs
  have block' : ∀ f ∈ Hook.compactTests, ∀ i j,
      D1.tested M' (compactProbe f) (D1.cart2 (D1.fzTensor M' κ 0) i j) =
        StressTrace.mixed (fun a b => (C.T a b f).act) i j :=
    fun f hf i j => (quotient_block M encode κ f hf i j).trans (block f hf i j)
  have axial' : ∀ f ∈ Hook.compactTests, ∀ j,
      D1.tested M' (compactProbe f) (D1.cart (D1.J M') j) = Hook.sg j • (C.J j f).act :=
    fun f hf j => (quotient_axial M encode f hf j).trans (axial f hf j)
  have stable : ∀ r : SL2, ∀ {b}, b ∈ compactKernel M encode →
      U₀ r b ∈ compactKernel M encode :=
    slot_invariant (F:=G) (q:=q) h cov unit mul strong motion
  have vc := quotient_covariant stable cov
  have current := quotient_current stable vector
  have measured : smearCovariant T M' compactProbe (vectorCurrent M') (fun r w => spinTest r w) :=
    slot_component (F:=G) (q:=q) (M:=M') vc (slot_vector current)
  have rot := quotient_rotations (F:=G) (q:=q) h cov law unit mul strong motion vector stable
  have base' : ((compactKernel M encode).mkQ.comp B₀) (fourDotted (1,0)) =
      M'.Bstar := congrArg (compactKernel M encode).mkQ base
  have quartic' := quotient_quartic stable quartic
  have prim := slot_primitive (F:=G) (q:=q) hs vc unit mul strong motion base' quartic'
  have scalar' := slot_component (F:=G) (q:=q) (M:=M') (X:=fun _ : Unit => M'.X)
    (ρ:=fun _ i => i) vc (fun r _ => quotient_fixed stable scalar (spinTranspose r))
  have tensor' := slot_component (F:=G) (q:=q) (M:=M')
    (X:=fun z => ((compactKernel M encode).mkQ.comp B₀) (fourDotted z))
    (ρ:=pullSpinor) vc (fun r z => quartic' (spinTranspose r) z)
  have frames (z : Z) (w : Momentum) (_ : orthogonalFrame z w) (hz : det z (perp z) = 1) :=
    quotient_frame (F:=G) (q:=q) stable (frame_samples (F:=G) (q:=q) h ha ho (restrictSpin U₀) v hz w)
  have raw := StressTrace.primaries M' C compactProbe κ (physical_derivative e') block' axial'
  have cons := stress_conserved raw
  have charge := stress_from_words cyclic cons stress
  have var := variations_from_tests reg loc variations
  obtain ⟨power,request⟩ := laboratory_metric (F:=G) (q:=q) reg loc C o hk hs raw charge cons cyclic
    var T unit mul strong motion law measured scalar' tensor' prim
    (quotient_vacuum (sample_vacuum loc h ha hv)) (frameLabels M label a one (restrictSpin U₀) v)
    frames (frame_parities (F:=G) (q:=q) h a one (restrictSpin U₀) v)
  obtain ⟨d,hd,hz,rest⟩ := laboratory_finish (F:=G) (q:=q) reg loc h T unit mul strong motion cov stat
    (fun k => turns_from_tests reg loc (turn k)) var law pos lines rot frames power request
  refine ⟨d,hd,fun i => ?_,rest⟩
  have p := StressTrace.primaries M C encode κ (physical_derivative e) block axial
  exact (primary_values (F:=G) (q:=q) e e' p raw o κ i
    (show 0 < 2*d by positivity)).trans (hz i)

#print axioms XuGap.Compose.gap_from_laboratory_frames
end XuGap
