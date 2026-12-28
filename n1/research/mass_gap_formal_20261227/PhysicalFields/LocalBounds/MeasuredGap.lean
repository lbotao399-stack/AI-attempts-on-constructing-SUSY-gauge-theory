import LocalBounds.StressTrace
import LocalBounds.TraceGap

/-!
# Conditional gap for the measured stress with its trace restored

The compact input is the symmetric mixed block in the convention
S = T - g tr(T)/3. Both Ward normalization and conservation refer to
T. The tensor readout in the conclusion also uses the recovered field.
-/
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

omit [CompleteSpace H] in
theorem StressTrace.projected {A : Superalgebra U} (M : PointMultiplet A V τ)
    (read : ℝ → V →ₗ[ℂ] Op H) (o : Bool) (κ : ℝ) (χ : V) :
    D1.values M (D1.fzTensor M κ χ) read o κ =
      D1.values M (D1.fzTensor M κ 0) read o κ ∧
    D1.gradients M (D1.fzTensor M κ χ) read o κ =
      D1.gradients M (D1.fzTensor M κ 0) read o κ := by
  constructor
  · funext i E
    simp only [D1.values, D1.trace_independent]
  · funext i E
    simp only [D1.gradients, D1.trace_independent]

theorem Compose.gap_from_measured_stress (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : (regularFamily Ψ).Local g q.positive hookTests) (C : Currents ((regularFamily Ψ).build g q.positive hookTests loc))
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (encode : Hook.S → τ)
    (entries : physicalSmears ((regularFamily Ψ).build g q.positive hookTests loc) M encode)
    (deriv : ∀ f ∈ Hook.compactTests, ∀ i x,
      D1.tested M (encode f) (D1.partialField M i x) = -D1.tested M (encode (Hook.D i f)) x)
    (block : ∀ f ∈ Hook.compactTests, ∀ i j,
      D1.tested M (encode f) (D1.cart2 (D1.fzTensor M κ 0) i j) =
        StressTrace.mixed (fun a b => (C.T a b f).act) i j)
    (axial : ∀ f ∈ Hook.compactTests, ∀ j,
      D1.tested M (encode f) (D1.cart (D1.J M) j) = Hook.sg j • (C.J j f).act)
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
      (∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M
          (D1.fzTensor M κ (StressTrace.shift (D1.fzTensor M κ 0))) (readFromTests entries) o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport (physicalMeasure m), z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  have raw := StressTrace.primaries M C encode κ deriv block axial
  rw [(StressTrace.projected M (readFromTests entries) o κ
    (StressTrace.shift (D1.fzTensor M κ 0))).1]
  exact gap_from_metric_smears g Ψ q loc C M o hk encode entries raw stress cons cyclic
    variations T unit mul strong motion turn law vector

#print axioms XuGap.StressTrace.projected
#print axioms XuGap.Compose.gap_from_measured_stress

end XuGap
