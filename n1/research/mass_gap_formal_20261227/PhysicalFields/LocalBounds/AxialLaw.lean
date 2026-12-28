import LocalBounds.AxialPair
import LocalBounds.JointDense
/-! Vacuum covariance on every compact test from that of the same four-current.
The two test vectors are compared inside one positive energy band.
Strong exhaustion is used only after the scalar change of variables. -/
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

variable {φ : Fields m hookTests Λ}

theorem Compose.axial_covariance (g : Generators m) (C : Currents φ)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    {B : D1.Vec → D1.Vec → V} (raw : PhysicalHook.Primaries M C encode B)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (cov : formCovariant s T read (vectorCurrent M) (fun h w => spinTest h w))
    (h : SL2) (f : Hook.S) (hf : HasCompactSupport (Hook.S.val f)) (w : D2.V) :
    T h (axialTest C f (spinTest h w)) =
      axialTest C (spinTestFunction h f) w := by
  apply two_cut_ext g q.positive T unit mul strong motion h
  intro e he u x hx hu hx'
  rw [axial_pair g C hf _ he hu,axial_pair g C (spin_test_compact h hf) _ he hx']
  let L : D2.V → ℂ := fun t => (f.val t:ℂ) *
    ⟪(m.move t u:H),axialVector C e (spinTest h w)⟫_ℂ
  have ch : (∫ t, L (spinTest h t)) = ∫ t, L t :=
    (spin_volume h).integral_comp' (f := (spinTest h).toHomeomorph.toMeasurableEquiv) L
  refine ch.symm.trans (integral_congr_ae ?_)
  filter_upwards with t
  have tx : T h (m.move (spinTest h t) u) = (m.move t x:H) :=
    (motion h t u).symm.trans (congrArg (m.U t) hx)
  have k := cov h w _ s.Ω _ s.Ω tx (spin_vacuum g T mul motion h) e he
    (fixed_translate m he hu _) (s.fix he.le) (fixed_translate m he hx' _) (s.fix he.le)
  rw [vector_column C a G same test raw he,vector_column C a G same test raw he] at k
  exact congrArg (fun z => (f.val (spinTest h t) : ℂ) * z) k.symm

#print axioms XuGap.Compose.axial_covariance
end XuGap
