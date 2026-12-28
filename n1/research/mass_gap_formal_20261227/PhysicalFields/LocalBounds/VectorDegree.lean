import LocalBounds.LightCurrent
import LocalBounds.AxisOffset
import LocalBounds.RayDegree
/-! The null and transverse fields use the same four-vector current and
the same chiral variation on the physical cut. -/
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

variable {L : Finset UniformGradient.Chart}

theorem Compose.vector_null_degree
    (cov : formCovariant s T read (vectorCurrent M) (fun h w => spinTest h w)) (hz : direction z 0 = 1) :
    vectorCurrent M (direction z) ∈ weightSpace s T (rayAxis z) read 1 := by
  apply weight_component cov (direction z)
  intro e he
  rw [packetWeight,Real.log_inv,mul_one,neg_neg,Real.exp_log he.1,←current_scale,boost_null hz he.1]

theorem Compose.vector_transverse_degree
    (cov : formCovariant s T read (vectorCurrent M) (fun h w => spinTest h w)) (p : Probe L) :
    vectorCurrent M (coordinates p.w) ∈ weightSpace s T (rayAxis p.spinor) read 0 := by
  apply weight_component cov (coordinates p.w)
  intro e he
  simp [axis_fixed p he.1,packetWeight]

theorem Compose.diag_current (M : PointMultiplet q.physical V τ) (z : Z) :
    diag (odd M) z = (-1/(2*M.cX)) • D1.barz M z (vectorCurrent M (direction z)) := by
  rw [current_null]
  simp [diag,odd,bar,lin,D1.barz,D1.mix,D1.jz]
  module

theorem Compose.offset_current (M : PointMultiplet q.physical V τ) (z : Z) (w : Spacetime) :
    offsetVector M z w = (-1/(2*M.cX)) • D1.barz M z (vectorCurrent M w) := by
  simp [offsetVector,UniformGradient.north,south,odd,lin,D1.barz,D1.mix,D1.jz,vectorCurrent]
  module

theorem Compose.diag_degree
    (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (cov : formCovariant s T read (vectorCurrent M) (fun h w => spinTest h w)) (hz : direction z 0 = 1)
    (w : rayWeightLaw q T (rayAxis z) z) :
    diag (odd M) z ∈ weightSpace s T (rayAxis z) read (3/2) := by
  have h := (chiral_degrees G same hz w (current_even M _) (vector_null_degree cov hz)).2
  rw [show (1:ℝ)+1/2 = 3/2 by norm_num] at h
  rw [diag_current]
  exact Submodule.smul_mem _ _ h

theorem Compose.offset_degree
    (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (cov : formCovariant s T read (vectorCurrent M) (fun h w => spinTest h w)) (p : Probe L)
    (w : rayWeightLaw q T (rayAxis p.spinor) p.spinor) :
    offsetVector M p.spinor (coordinates p.w) ∈ weightSpace s T (rayAxis p.spinor) read (1/2) := by
  have h := (chiral_degrees G same p.normalized.1 w (current_even M _)
    (vector_transverse_degree cov p)).2
  rw [zero_add] at h
  rw [offset_current]
  exact Submodule.smul_mem _ _ h

#print axioms XuGap.Compose.vector_null_degree
#print axioms XuGap.Compose.vector_transverse_degree
#print axioms XuGap.Compose.diag_current
#print axioms XuGap.Compose.offset_current
#print axioms XuGap.Compose.diag_degree
#print axioms XuGap.Compose.offset_degree
end XuGap
