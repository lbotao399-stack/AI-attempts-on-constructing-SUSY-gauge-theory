import LocalBounds.LaboratoryFrames
import LocalBounds.CurrentGap
import LocalBounds.RealLaboratory
/-! Use the original tested stress normalization. Only the names of
the real dual fields change under the auxiliary construction. -/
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

theorem Compose.gap_from_current_laboratory (g : Generators m) (G : PointFamily m Λ) (reg : regularOnCore G)
    (q : Charges g G.grade)
    (loc : G.Local g q.positive hookTests)
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (encode : Hook.S → τ)
    (label : Bool → V → Λ) (h : sampleLabels (F:=G) M encode label)
    (a one : V) (ha : scalarSample M encode a) (ho : unitSample M encode one)
    (stress : sampleStressLaw (G.build g q.positive hookTests loc) M encode κ)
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
  have request := gap_from_laboratory_frames g (realFamily G) (show regularOnCore (realFamily G) from reg) q
    (real_local (q:=q) loc) (sampledCurrents reg loc h κ) M o hk encode label
    (real_samples h) a one ha ho (measured_stress reg loc h κ) (measured_axial reg loc h κ)
    ((sample_stress_iff reg loc h κ).mp stress) (real_cyclic (q:=q) loc cyclic)
    (real_variations variations) T unit mul strong motion (fun k => real_turns (turn k))
    law U₀ cov scalar vector v pos hv B₀ base quartic stat
    (real_laboratory_read (F:=G) (q:=q) loc h lines)
  rw [real_reading (q:=q) loc h] at request
  exact request

#print axioms XuGap.Compose.gap_from_current_laboratory
end XuGap
