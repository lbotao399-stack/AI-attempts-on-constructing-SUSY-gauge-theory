import LocalBounds.QuotientRequests
import LocalBounds.QuotientStress
import LocalBounds.PrimaryValues
import LocalBounds.WeakGap
/-! The measured label theorem. Covariance of both supercharges on
the field space is now a consequence, including for an abstract test
type not separated by the chosen measurements. The quotient is internal. -/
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
attribute [local instance] spinAct spin_measurable_action joint_columns_finite

variable {H : Type} {V τ : Type} {Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}

theorem Compose.gap_from_measured_frames (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : (regularFamily Ψ).Local g q.positive hookTests) (C : Currents ((regularFamily Ψ).build g q.positive hookTests loc))
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (encode : Hook.S → τ)
    (label : Bool → V → Λ) (h : sampleLabels (F:=regularFamily Ψ) M encode label)
    (a one : V) (ha : scalarSample M encode a) (ho : unitSample M encode one)
    (block : ∀ f ∈ Hook.compactTests, ∀ i j,
      D1.tested M (encode f) (D1.cart2 (D1.fzTensor M κ 0) i j) =
        StressTrace.mixed (fun a b => (C.T a b f).act) i j)
    (axial : ∀ f ∈ Hook.compactTests, ∀ j,
      D1.tested M (encode f) (D1.cart (D1.J M) j) = Hook.sg j • (C.J j f).act)
    (stress : weakStress C g)
    (cyclic : ((regularFamily Ψ).build g q.positive hookTests loc).HilbertCyclic)
    (variations : smearVariations (regularFamily Ψ) q)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (turn : ∀ k : SU2, smearTurns (regularFamily Ψ) q k.val (T k.val)) (law : dottedLaw q T)
    (U₀ : SL2 →* (V ≃ₗ[ℂ] V)) (cov : slotCovariant T M encode U₀)
    (scalar : ∀ r, U₀ r M.X = M.X)
    (vector : ∀ r i j, U₀ r (M.J i j) =
      D1.mix (matrixColumn r i) (D1.jz M (bar (matrixColumn r j))))
    (v ξ : ℂ)
    (hξ : ξ ≠ 0) (root : v^2 = ξ)
    (hv : ((regularFamily Ψ).point (label false a)).form s.Ω s.Ω = v)
    (B₀ : BoostCover.Tensor 4 0 →ₗ[ℂ] V)
    (base : B₀ (fourDotted (1,0)) = M.Bstar)
    (quartic : ∀ r z, U₀ r (B₀ (fourDotted z)) = B₀ (fourDotted (dottedImage r z))) :
    measuredRequests (F:=regularFamily Ψ) (q:=q) T (frameLabels M label a one (restrictSpin U₀) v) v ξ
      (∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M
          (D1.fzTensor M κ (StressTrace.shift (D1.fzTensor M κ 0))) (readFromTests (samples_physical loc h)) o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport (physicalMeasure m), z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  let M' := compactMultiplet M encode
  have hs := quotient_samples (F:=regularFamily Ψ) (q:=q) h
  have e := samples_physical (F:=regularFamily Ψ) (q:=q) loc h
  have e' := samples_physical (F:=regularFamily Ψ) (q:=q) loc hs
  have block' : ∀ f ∈ Hook.compactTests, ∀ i j,
      D1.tested M' (compactProbe f) (D1.cart2 (D1.fzTensor M' κ 0) i j) =
        StressTrace.mixed (fun a b => (C.T a b f).act) i j :=
    fun f hf i j => (quotient_block M encode κ f hf i j).trans (block f hf i j)
  have axial' : ∀ f ∈ Hook.compactTests, ∀ j,
      D1.tested M' (compactProbe f) (D1.cart (D1.J M') j) = Hook.sg j • (C.J j f).act :=
    fun f hf j => (quotient_axial M encode f hf j).trans (axial f hf j)
  have stable : ∀ r : SL2, ∀ {b}, b ∈ compactKernel M encode →
      U₀ r b ∈ compactKernel M encode :=
    slot_invariant (F:=regularFamily Ψ) (q:=q) h cov unit mul strong motion
  have vc := quotient_covariant stable cov
  have current := quotient_current stable vector
  have measured : smearCovariant T M' compactProbe (vectorCurrent M') (fun r w => spinTest r w) :=
    slot_component (F:=regularFamily Ψ) (q:=q) (M:=M') vc (slot_vector current)
  have input := gap_from_weak_stress g Ψ q loc C M' o hk compactProbe e'
    block' axial' stress cyclic variations T unit mul strong motion turn law measured
  have request := quotient_requests (F:=regularFamily Ψ) (q:=q) loc h ha ho cov law
    unit mul strong motion scalar vector v ξ hξ root hv base quartic input
  apply measured_mono (F:=regularFamily Ψ) (q:=q) request
  rintro ⟨d,hd,hz,rest⟩
  refine ⟨d,hd,fun i => ?_,rest⟩
  have p := StressTrace.primaries M C encode κ (physical_derivative e) block axial
  have p' := StressTrace.primaries M' C compactProbe κ (physical_derivative e') block' axial'
  exact (primary_values (F:=regularFamily Ψ) (q:=q) e e' p p' o κ i
    (show 0 < 2*d by positivity)).trans (hz i)

#print axioms XuGap.Compose.gap_from_measured_frames
end XuGap
