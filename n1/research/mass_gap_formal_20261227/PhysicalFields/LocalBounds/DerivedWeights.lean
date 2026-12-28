import LocalBounds.DegreeLabel
/-! Derive all site and auxiliary null weights from one scalar, one current
and one dotted quartic, without per-probe transformation assumptions. -/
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

variable {i : Λ} {L : Finset UniformGradient.Chart}
    {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

theorem Compose.degree_null (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (law : dottedLaw q T) (cov : formCovariant s T read (vectorCurrent M) (fun h w => spinTest h w))
    (p : Probe L) (tag : oddTag M encode p i) : nullSample T M encode p i := by
  have w := axis_weyl q T unit mul strong motion law p.normalized.1
  have h := diag_degree G same cov p.normalized.1 w
  refine ⟨tag.1,tag.2,degree_label reg loc a G same test T unit mul strong motion
    (probe_axis p) h ?_⟩
  exact fun f => (tag.1 f).trans (null_tested M _ _).symm

theorem Compose.derived_weights (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (law : dottedLaw q T) (scalar : formCovariant s T read (fun _ : Unit => M.X) (fun _ i => i))
    (cov : formCovariant s T read (vectorCurrent M) (fun h w => spinTest h w))
    (quartic : formCovariant s T read (fun z => B (fourDotted z)) pullSpinor)
    (tensor : primitiveTensor M R encode B)
    (p : Probe L) (h : compactFields M R encode v ℓ (companion p) p.w) :
    siteWeights T F p ℓ := by
  have w := axis_weyl q T unit mul strong motion law p.normalized.1
  refine ⟨degree_spin reg q T unit mul strong motion (probe_axis p) ?_,
    degree_label reg loc a G same test T unit mul strong motion (probe_axis p)
      (diag_degree G same cov p.normalized.1 w) ?_,
    degree_label reg loc a G same test T unit mul strong motion (probe_axis p)
      (offset_degree G same cov p w) ?_,
    degree_label reg loc a G same test T unit mul strong motion (probe_axis p)
      (primitive_degree G same cov quartic p w) ?_⟩
  · exact scalar_degree loc a G same test scalar (fun f => (h f).1)
  · exact fun f => (h f).2.1.trans (null_tested M _ _).symm
  · exact fun f => (h f).2.2.1.trans (offset_tested M _ _ _).symm
  · exact fun f => (h f).2.2.2.trans (test_primitive tensor (companion p) f _).symm

#print axioms XuGap.Compose.degree_null
#print axioms XuGap.Compose.derived_weights
end XuGap
