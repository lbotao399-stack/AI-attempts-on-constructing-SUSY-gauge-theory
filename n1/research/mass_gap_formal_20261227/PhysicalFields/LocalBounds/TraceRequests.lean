import LocalBounds.OriginGap
/-! This composition does not depend on the choice of representative of
the stress. The same physical projections and the same primary packet
are used at every request boundary. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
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
local notation "OpH" => H →L[ℂ] H
local notation "lo" => 𝓝[>] (0:ℝ)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul




variable {α : Type} {n : Spatial} {j : ℝ} {T : SL2 → H ≃ₗᵢ[ℂ] H}

attribute [local instance] spinAct spin_measurable_action joint_columns_finite

theorem Compose.need_metric (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (cyclic : (F.build g q.positive hookTests loc).HilbertCyclic)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (turn : ∀ k : SU2, turnsFamily F (T k.val))
    (variations : rawVariations F q) (law : dottedLaw q T)
    (vector : formCovariant s T read (vectorCurrent M) (fun h w => spinTest h w))
    {result : Prop} (requests : from_tests (Op H) M m.tr read
      (physicalProj m Spectral.timelike) s.Ω result) :
    from_smear_covariance T M encode result := by
  have commute := (physical_spectrum q T unit mul strong motion).2.2.2.2.2.2.2
    _ Spectral.meas_timelike
  have bound := ((physical_pvm g q.positive).2.2.2.1 _ Spectral.meas_timelike).2.1
  refine need_smear_covariance reg loc a G same test T unit mul strong motion law vector ?_
  refine need_angular_samples loc cyclic a G same test T unit mul strong motion variations law ?_
  refine need_primitive_order loc cyclic a G same test T unit mul strong motion ?_
  refine need_powers loc T unit mul strong motion variations law ?_
  refine need_boxes loc T unit mul strong motion variations law ?_
  refine need_tensors T ?_
  refine need_primitive loc T unit mul strong motion ?_
  refine need_weights loc T unit mul strong motion ?_
  refine need_boosts loc T unit mul strong motion turn variations law ?_
  refine need_expansions loc ?_
  refine need_compact loc a G (fun t ht => (same t ht).2) test ?_
  exact need_sites (Op H) M (physical_pieces s) bound (fun e he => (commute e he).1)
    (fun e he => (commute e he).2) requests

#print axioms XuGap.Compose.need_metric
end XuGap
