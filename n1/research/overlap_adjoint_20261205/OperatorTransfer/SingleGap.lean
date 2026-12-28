import SingleRequests
import PhysicalTrace
import LocalBounds.Kinematics

/-!
# The two finite probe lists for the gap

The physical stress retains its metric term. The premise Ψ.Local
requires all sixteen graded graph-corner relations at spacelike
separation. Smooth-core locality alone is weaker.
-/
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Fields Sector Motion Generators Charges Currents Ops hookTests Packet)

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000


attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] spinAct spin_measurable_action joint_columns_finite

variable {H : Type} {V τ : Type} {Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}

theorem gap_from_single_fields (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : Ψ.Local g q.positive hookTests) (C : Currents (Ψ.build g q.positive hookTests loc))
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Packet) (encode : Hook.S → τ)
    (read : ℝ → V →ₗ[ℂ] Op H)
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).trans = m.tr t ∧ (F t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (F t ht).test n = encode (a.probe hookTests n))
    {χ : V} (raw : PhysicalHook.Primaries M C encode (D1.fzTensor M κ χ))
    (stress : C.StressLaw) (div : rawDivergence Ψ g C.stress)
    (cyclic : (Ψ.build g q.positive hookTests loc).HilbertCyclic)
    (variations : rawVariations Ψ q)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (turn : ∀ k : SU2, turnsFamily Ψ (T k.val)) (law : dottedLaw q T)
    (field : ∀ h f, HasCompactSupport (Hook.S.val f) → ∀ i,
      T h (axialTest C f (spinTest h (Hook.e i))) =
        axialTest C (spinTestFunction h f) (Hook.e i)) :
    from_single_fields T M encode
      (∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M (D1.fzTensor M κ χ) read o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport (physicalMeasure m), z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  refine need_single_fields loc variations T unit mul strong motion law ?_
  refine need_tensors T ?_
  refine need_primitive loc T unit mul strong motion ?_
  refine need_weights loc T unit mul strong motion ?_
  refine need_boosts loc T unit mul strong motion turn variations law ?_
  refine need_expansions loc ?_
  refine need_compact loc a F (fun t ht => (same t ht).2) test ?_
  obtain ⟨cons,core,locality,ward⟩ := point_laws (q := q) (loc := loc) C div cyclic variations
  have commute := (physical_spectrum q T unit mul strong motion).2.2.2.2.2.2.2
    _ Spectral.meas_timelike
  have bound := ((physical_pvm g q.positive).2.2.2.1 _ Spectral.meas_timelike).2.1
  exact need_sites (Op H) M (physical_pieces s) bound (fun e he => (commute e he).1)
    (fun e he => (commute e he).2)
    (from_physical_trace (Op H) g (Ψ.build g q.positive hookTests loc) C q M o hk a encode
      read F same test raw stress cons core locality ward T unit mul strong motion field)

theorem rank_one {d : ℝ} (hd : 0 ≤ d)
    (range : LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H))
    (v : H) :
    s.P d v = ⟪(s.Ω:H),v⟫_ℂ • (s.Ω:H) := by
  have mem : s.P d v ∈ Submodule.span ℂ ({(s.Ω:H)} : Set H) := by
    rw [← range]
    exact ⟨v,rfl⟩
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp mem
  have hv : ⟪(s.Ω:H),v⟫_ℂ = z := by
    calc
      _ = ⟪s.P d s.Ω,v⟫_ℂ := by rw [s.fix hd]
      _ = ⟪(s.Ω:H),s.P d v⟫_ℂ := s.cut.hermitian d hd s.Ω v
      _ = z := by rw [← hz,inner_smul_right,inner_self_eq_norm_sq_to_K,Submodule.norm_coe,s.unit]; simp
  rw [hv,hz]

#print axioms XuGap.EnergyUnits.gap_from_single_fields
#print axioms XuGap.EnergyUnits.rank_one
end EnergyUnits
end XuGap
