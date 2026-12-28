import LocalBounds.TraceRead
import LocalBounds.TraceRequests
/-! Metric-corrected primary smears. Conservation is required only for the
actual unprojected compact stress and is independent of the projected
representative used in the estimates. -/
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


theorem Compose.compact_ward {F : PointFamily m Λ} {q : Charges g F.grade}
    (loc : F.Local g q.positive hookTests) (h : rawVariations F q) :
    local_variation (F.build g q.positive hookTests loc) q := by
  let φ := F.build g q.positive hookTests loc
  refine variation_of_single φ q ?_
  intro x r _ b f hf z w
  exact φ.super_local q (point_variations (F:=F) (q:=q) (loc:=loc) h) (diamond x r) b f hf z w

theorem Compose.gap_from_metric_smears (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : (regularFamily Ψ).Local g q.positive hookTests) (C : Currents ((regularFamily Ψ).build g q.positive hookTests loc))
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (encode : Hook.S → τ)
    (entries : physicalSmears ((regularFamily Ψ).build g q.positive hookTests loc) M encode)
    {χ : V} (raw : PhysicalHook.Primaries M C encode (D1.fzTensor M κ χ))
    (stress : C.StressLaw) (cons : Hook.Conserved C.T)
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
  let φ := (regularFamily Ψ).build g q.positive hookTests loc
  let a := Packet.standard
  let read := readFromTests entries
  let G := realFromTests entries raw a
  have same : ∀ e, ∀ he : 0 < e, (G e he).trans = m.tr e ∧ (G e he).read = read e :=
    fun _ _ => ⟨rfl,rfl⟩
  have test : ∀ e, ∀ he : 0 < e, ∀ n, (G e he).test n = encode (a.probe hookTests n) :=
    fun _ _ _ => rfl
  have cov := current_covariance (F:=regularFamily Ψ) (q:=q) loc C a G same test raw vector
  have core := φ.energy_cyclic g q.positive cyclic
  have locality := φ.strong_local ((regularFamily Ψ).graphs g q.positive hookTests loc)
  have ward := compact_ward (F:=regularFamily Ψ) (q:=q) loc variations
  refine need_metric (canonical_regular Ψ) loc cyclic a G same test T unit mul strong motion
    turn variations law cov ?_
  refine from_metric_translations (Op H) g φ C q M o hk a encode read G same test raw
    stress cons core locality ward T unit mul strong motion ?_
  intro h f hf i
  exact axial_covariance g C a G same test raw T unit mul strong motion cov h f hf _

#print axioms XuGap.Compose.compact_ward
#print axioms XuGap.Compose.gap_from_metric_smears
end XuGap
