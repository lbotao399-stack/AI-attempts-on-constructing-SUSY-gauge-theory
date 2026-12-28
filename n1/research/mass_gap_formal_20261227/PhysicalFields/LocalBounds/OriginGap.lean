import LocalBounds.OriginSmears
/-! Recover all positive energy readings and the real smear family
from the unprojected compact fields. -/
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


theorem Compose.gap_from_physical_smears (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : (regularFamily Ψ).Local g q.positive hookTests) (C : Currents ((regularFamily Ψ).build g q.positive hookTests loc))
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (encode : Hook.S → τ)
    (entries : physicalSmears ((regularFamily Ψ).build g q.positive hookTests loc) M encode)
    (raw : PhysicalHook.Primaries M C encode (D1.fzTensor M κ 0))
    (stress : C.StressLaw) (div : rawDivergence (regularFamily Ψ) g C.stress)
    (cyclic : ((regularFamily Ψ).build g q.positive hookTests loc).HilbertCyclic)
    (variations : rawVariations (regularFamily Ψ) q)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (turn : ∀ k : SU2, turnsFamily (regularFamily Ψ) (T k.val)) (law : dottedLaw q T)
    (vector : smearCovariant T M encode (vectorCurrent M) (fun h w => spinTest h w)) :
    from_smear_covariance (F:=regularFamily Ψ) T M encode
      (∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M (D1.fzTensor M κ 0) (readFromTests entries) o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport (physicalMeasure m), z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  exact gap_from_smear_covariance g Ψ q loc C M o hk Packet.standard encode
    (readFromTests entries) (realFromTests entries raw Packet.standard)
    (fun _ _ => ⟨rfl,rfl⟩) (fun _ _ _ => rfl) raw stress div cyclic variations
    T unit mul strong motion turn law vector

#print axioms XuGap.Compose.gap_from_physical_smears
end XuGap
