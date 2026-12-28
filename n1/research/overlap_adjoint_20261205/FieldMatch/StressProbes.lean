import TraceTranslations
import PhysicalGap

/-!
# From the distributional stress identity to the two physical probe lists

Apply each of the request reductions to the same intrinsic translation
theorem. In particular, conservation of the measured stress is used
before the projected tensor computation.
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

theorem probes_with_stress (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : Ψ.Local g q.positive hookTests) (C : Currents (Ψ.build g q.positive hookTests loc))
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Packet) (encode : Hook.S → τ)
    (read : ℝ → V →ₗ[ℂ] Op H)
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).trans = m.tr t ∧ (F t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (F t ht).test n = encode (a.probe hookTests n))
    {stressField : D1.Vec → D1.Vec → V}
    (symm : ∀ u v, stressField u v = stressField v u)
    (id : D1.Stress M stressField κ)
    (raw : PhysicalHook.Primaries M C encode stressField)
    (stress : C.StressLaw) (cons : Hook.Conserved C.T)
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
      (∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M (D1.fzTensor M κ 0) read o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport (physicalMeasure m), z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  let φ := Ψ.build g q.positive hookTests loc
  have core : φ.EnergyCyclic := φ.energy_cyclic g q.positive cyclic
  have locality : strong_local φ := φ.strong_local (Ψ.graphs g q.positive hookTests loc)
  have ward : local_variation φ q := by
    apply variation_of_single
    intro x r _ a f hf z w
    exact φ.super_local q (point_variations (q := q) (loc := loc) variations)
      (diamond x r) a f hf z w
  have commute := (physical_spectrum q T unit mul strong motion).2.2.2.2.2.2.2
    _ Spectral.meas_timelike
  have bound := ((physical_pvm g q.positive).2.2.2.1 _ Spectral.meas_timelike).2.1
  have initial := physical_translations (Op H) g φ C q M o hk a encode read F same test
    symm id raw stress cons core locality ward T unit mul strong motion field
  have sites := need_sites (Op H) M (physical_pieces s) bound (fun e he => (commute e he).1)
    (fun e he => (commute e he).2) initial
  have compact := need_compact loc a F (fun t ht => (same t ht).2) test sites
  have expanded := need_expansions loc compact
  have boosted := need_boosts loc T unit mul strong motion turn variations law expanded
  have weights := need_weights loc T unit mul strong motion boosted
  have primitive := need_primitive loc T unit mul strong motion weights
  exact need_single_fields loc variations T unit mul strong motion law (need_tensors T primitive)

#print axioms XuGap.EnergyUnits.probes_with_stress
end EnergyUnits
end XuGap
